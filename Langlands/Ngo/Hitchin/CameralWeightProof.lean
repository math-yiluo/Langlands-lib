import Langlands.Ngo.Hitchin.CameralDisc
import Langlands.Ngo.Hitchin.CameralWeightFibre
import Langlands.Ngo.Hitchin.DiscExistence
import Langlands.Ngo.Hitchin.LineTwistProperty
import Langlands.Ngo.Hitchin.WeightChoice
import Langlands.Ngo.ToralTwistCoverProof

/-! # Local weights of the split cameral normalization defect -/

noncomputable section
universe u v w z
open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgebraicSpace
open CommRingCat (ofHom)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Langlands.Ngo.Hitchin
open FramedFibre

private lemma extend_section_eq {k K Ω : Type u} [Field k] [Field K] [Field Ω]
    {X A : Over (Spec (.of k))} {C : Over X.left}
    (e : (schemeYoneda (Spec (.of k))).obj A ≅ base X C)
    {t : Spec (.of K) ⟶ Spec (.of k)} (d : FormalDisc X t) (φ : K →+* Ω)
    (b : Spec (.of Ω) ⟶ A.left) {v : Spec (.of Ω) ⟶ Spec (.of k)}
    (hv : b ≫ A.hom = v) (h : Spec.map (ofHom φ) ≫ t = v) :
    d.extend φ h ≫ (pointSection e b hv).left =
      d.extend φ rfl ≫ (pointSection e b (hv.trans h.symm)).left := by
  cases h
  rfl

private lemma extend_special {k K Ω : Type u} [Field k] [Field K] [Field Ω]
    {X A : Over (Spec (.of k))} [Smooth X.hom] {C : Over X.left}
    (e : (schemeYoneda (Spec (.of k))).obj A ≅ base X C) (rs : C.left.Opens)
    {t : Spec (.of K) ⟶ Spec (.of k)} (d : FormalDisc X t) (φ : K →+* Ω)
    (b : Spec (.of Ω) ⟶ (regularBase X rs (evaluation X e)).left)
    (hb : b ≫ (regularBase X rs (evaluation X e)).hom = Spec.map (ofHom φ) ≫ t) :
    let j := regularInclusion X rs (evaluation X e)
    d.extend φ hb.symm ≫ (special rs (evaluation X e) b).left =
      d.extend φ rfl ≫ (pointSection e (b ≫ j.left)
        (by simpa using hb : (b ≫ j.left) ≫ A.hom = Spec.map (ofHom φ) ≫ t)).left := by
  intro j
  have hj : (b ≫ j.left) ≫ A.hom = b ≫ (regularBase X rs (evaluation X e)).hom := by
    rw [Category.assoc, Over.w j]
  refine Eq.trans ?_ (extend_section_eq e d φ _ hj hb.symm)
  dsimp only [special, regularParameter, pointSection]
  rw [← Category.assoc, ← Functor.map_comp]
  rfl

attribute [local instance] finite_weylGroup

/-- The split cameral normalization defect is the sum of local weights, and
every equivariant toral presentation on a formal disc computes its weight. -/
theorem cameralWeight : CameralWeightStatement.{u,v,w,z} := by
  intro k _ _ X _ _ _ ι _ M N _ _ _ _ _ _ P _ β hk Θ _ _ ρ act B δ E H R _ _ s F hs ht hf D _ _
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro C T π rs A _ e σ hπ hσ U Δ
  obtain ⟨_, _, _, _⟩ := toralTwistCover k P β hk X.hom ρ act B
  let V : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ U.left),
      (Over.mk (b ≫ U.hom) ⟶ X) → ℕ → Prop :=
    fun _ _ _ b => IsValue σ π F (special rs (evaluation X e) b)
  have hp (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ U.left)
      (x : Over.mk (b ≫ U.hom) ⟶ X) : ∃ n, V Ω b x n := by
    obtain ⟨d, hd, α, ha, hfin, hdisc⟩ := existsCameralDisc_at β hk E H s F hs hf σ hσ
      (regularParameter X rs (evaluation X e)) (genericallyRegular_regularParameter X rs (evaluation X e)) b x
    refine ⟨_, value_of_disc σ π F (special rs (evaluation X e) b) d (RingHom.id Ω)
      spec_id_comp x ?_ α ha hfin hdisc⟩
    rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, hd]
  obtain ⟨W, hW, hw⟩ := geometricWeight_of_finite_sums (X := X) (U := U) Δ V hp
    (fun _ _ _ b => fibre_sum rs (evaluation X e) β hk σ π hπ s F hs ht b)
  refine ⟨W, hW, ?_⟩
  intro K _ _ t d Ω _ _ φ b hb x hx aₓ q
  refine ⟨d.extend_pointSection_ne_bot φ e rs (regularInclusion X rs (evaluation X e))
    (genericallyRegular_regularParameter X rs (evaluation X e)) b hb, ?_⟩
  intro α ha hdisc hfin
  apply hw Ω b x
  apply value_of_disc σ π F (special rs (evaluation X e) b) d φ hb.symm x hx α ha hfin
  rw [extend_special e rs d φ b hb]
  exact hdisc

end Langlands.Ngo.Hitchin
