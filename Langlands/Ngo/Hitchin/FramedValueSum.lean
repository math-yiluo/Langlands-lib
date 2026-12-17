import Langlands.Ngo.Hitchin.FramedValue
import Langlands.Ngo.Hitchin.FramedPresentation
import Langlands.Ngo.Hitchin.FramedDiscSum
import Langlands.Ngo.Hitchin.DiscDominance

/-! # Summing arbitrary choices of local values on one split cameral fibre -/

noncomputable section
universe u v w z
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite IsLocalRing
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgebraicSpace
open CommRingCat (ofHom)
open scoped Langlands.Ngo.Local
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Langlands.Ngo.Hitchin.FramedFibre

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
    {R T C : Over X.left} {Ω : Type u} [Field Ω] {b : Spec (.of Ω) ⟶ Spec (.of k)}

private lemma constant_section {S : Scheme.{u}} (p : S ⟶ Spec (.of Ω))
    (d : Spec (.of (PowerSeries Ω)) ⟶ S) (h : d ≫ p = Spec.map (ofHom PowerSeries.C)) :
    (Spec.map (ofHom PowerSeries.constantCoeff) ≫ d) ≫ p = 𝟙 _ := by
  rw [Category.assoc, h, ← Spec.map_comp, ← Spec.map_id]
  congr 1

private lemma centre {S : Scheme.{u}} (d : Spec (.of (PowerSeries Ω)) ⟶ S)
    {Z : Scheme.{u}} (v : S ⟶ Z) :
    ((Spec.map (ofHom PowerSeries.constantCoeff) ≫ d) ≫ v) (closedPoint Ω) =
      (d ≫ v) (closedPoint (PowerSeries Ω)) := by
  have : IsLocalHom (ofHom (PowerSeries.constantCoeff (R := Ω))).hom :=
    ⟨fun _ h => PowerSeries.isUnit_iff_constantCoeff.mpr h⟩
  rw [Category.assoc, Scheme.Hom.comp_apply, Spec_closedPoint]

variable [SmoothOfRelativeDimension 1 X.hom] [QuasiCompact X.hom] [IsFinite R.hom] [Etale R.hom]
    [IsAlgClosed Ω] {ι : Type v} [Finite ι] {M : Type u} {N : Type z}
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ M] [Module.Finite ℤ M]
    [Module.Free ℤ N] [Module.Finite ℤ N] {P : RootDatum ι M N} [P.IsReduced]
    {Θ : Type w} [Group Θ] [Finite Θ] {act : Θ →* P.Aut} {τ : EtaleRightTorsor X.left Θ}
    {H : GroupScheme X.left} {σ : SchemeAction H T} {π : T ⟶ C} [IsFinite π.left]
    {F : DeckSections R H (weylAction act)} {a : Parameter X C (Over.mk b)}
    {Y Z : Scheme.{u}} [IsNoetherian Y] {q : Y ⟶ Spec (.of Ω)} {ξ : Z ⟶ Y}
    {y : Y ⟶ (splittingCover X R (Over.mk b)).left} {t : Y ⟶ T.left}
    {ρ : P.weylGroup ⋊[weylAction act] Θ →* Aut Y}

/-- Once the finite set of base points covers the projected support, the sum of
any choice of local values on it is the equivariant normalization defect. -/
theorem value_sum (β : P.Base) (hk : GoodCharacteristic Ω β)
    (s : τ.F.obj (op R)) (hs : ∀ U : Over X.left, Function.Bijective fun f : U ⟶ R => τ.F.map f.op s)
    (ht : ∀ θ : Θ, τ.F.map (F.deck θ).asIso.hom.op s =
      τ.act s (LocallyConstant.const R.left θ⁻¹))
    (h : Coordinates X σ π F a q ρ y t)
    (hY : topologicalKrullDim Y = 1) (hξ : IsCurveNormalization ξ)
    (μ : P.weylGroup ⋊[weylAction act] Θ →* Aut Z)
    (hμ : ∀ g, (μ g).asIso.hom ≫ ξ = ξ ≫ (ρ g).asIso.hom)
    (hρ : ∀ g, (ρ g).asIso.hom ≫ q = q) :
    ∃ J : Finset (Over.mk b ⟶ X), ∀ I : Finset (Over.mk b ⟶ X), J ⊆ I →
      ∀ m : (Over.mk b ⟶ X) → ℕ, (∀ x, IsValue σ π F a x (m x)) →
      equivariantNormalizationDefect Ω q ξ ρ μ hμ hρ (dualLatticeAction Ω (deckCharacterAction act)) =
        ∑ i : I, m i := by
  have : IsFinite y := MorphismProperty.of_isPullback h.square inferInstance
  have : IsFinite (splittingCover X R (Over.mk b)).hom :=
    inferInstanceAs (IsFinite (pullback.snd R.hom (family X (Over.mk b)).hom))
  have : QuasiCompact (curveMap X R b) := by unfold curveMap; infer_instance
  have : SmoothOfRelativeDimension 1 (curveMap X R b) := curveMap_smooth
  have : Smooth (curveMap X R b) := SmoothOfRelativeDimension.smooth 1 _
  have : IsNoetherian (splittingCover X R (Over.mk b)).left :=
    stacks_isNoetherian_of_locallyOfFiniteType (curveMap X R b)
  have hdim : topologicalKrullDim (splittingCover X R (Over.mk b)).left ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (curveMap X R b) 1
  obtain ⟨hfin, hcl⟩ := Defect.pushforward_finite_support y ξ hY hξ
  obtain ⟨J, hJ⟩ := frame_centres s F hs ht (b := b) _ hfin hcl
  refine ⟨J, ?_⟩
  intro I hI m hm
  choose u hu hx hc α hα hfinite hdisc hn using fun i : I => hm i.val
  have : ∀ i, Module.Finite (PowerSeries Ω) (Local.cameralAlgebra (α i)) := hfinite
  choose d f hd sq hw ho using fun i : I => presentation h (u i) (hu i) (α i) (hdisc i)
  let D := fun (i : I) (θ : Θ) => d i ≫ translation X F (Over.mk b) θ⁻¹
  have comp (i : I) (θ : Θ) : Completes (D i θ) := by
    apply hc i
    rw [show D i θ = d i ≫ translation X F (Over.mk b) θ⁻¹ from rfl, Category.assoc,
      translation_base, hd]
  refine Eq.trans (framed_disc_sum β hk y hξ hdim ρ μ hμ α D comp f sq hY q hρ hα hw ho ?_) ?_
  · let g := fun i : I => Spec.map (ofHom PowerSeries.constantCoeff) ≫ d i
    have hg (i : I) : g i ≫ curveMap X R b = 𝟙 _ := by
      apply constant_section
      rw [curveMap, ← Category.assoc, hd, hu]
    have ha (i : I) : g i ≫ underlying X R b = i.val.left := by
      unfold g underlying
      rw [Category.assoc, ← Category.assoc (d i), hd, hx]
    have he : (fun j : I × Θ => D j.1 j.2 (closedPoint (PowerSeries Ω))) =
        fun j : I × Θ => (g j.1 ≫ translation X F (Over.mk b) j.2⁻¹) (closedPoint Ω) :=
      funext fun j => (centre (d j.1) (translation X F (Over.mk b) j.2⁻¹)).symm
    intro x
    change x = (fun j : I × Θ => (g j.1 ≫ translation X F (Over.mk b) j.2⁻¹) (closedPoint Ω)) at he
    rw [he]
    exact hJ I hI g hg ha
  · exact Finset.sum_congr rfl fun i _ => (hn i).symm

end Langlands.Ngo.Hitchin.FramedFibre
