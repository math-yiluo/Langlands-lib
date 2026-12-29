import Langlands.Ngo.Hitchin.CameralPicardSupport
import Langlands.Ngo.Hitchin.CameralPicardDefectProof
import Langlands.Ngo.Hitchin.DiscLaurent

/-! # Local Picard factors on the discs of the discriminant calculation -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open CommRingCat (ofHom)
open scoped Langlands.Ngo.Local
namespace Langlands.Ngo.Hitchin
open DeltaCodimension
attribute [local instance] finite_weylGroup

theorem cameralPicardSupport : CameralPicardSupportStatement.{u,v,w,z} := by
  classical
  intro k _ X _ _ _ ι _ M N _ _ _ _ _ _ P _ β hk Θ _ _ ρ act B δ E H R _ _ s F hs ht hf
    D A a σ hπ hσ
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro rs U Δ Ω _ _ b p t Y I J H' j hd
  let := (Spec.preimage t).hom.toAlgebra
  have hΩ : GoodCharacteristic Ω β := by
    unfold GoodCharacteristic at hk ⊢
    rwa [← Algebra.ringChar_eq k Ω]
  obtain ⟨hex, S, hS, hsum⟩ := cameralDiscriminantSum k X β hk B E H R s F hs ht hf D A a σ hπ hσ Ω b
  obtain ⟨hJ, hH, hJs, hHs, hi, hbad⟩ := hd
  -- Choose the disc together with both frames before applying the sum formula.
  have atPoint (x : I) : ∃ (ξ : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω) (d : FormalDisc X t),
      d.point = x.left ∧ (x ∈ S → IsCameralDiscMap ξ ((CommGroupScheme.baseChange d.map).map j)) ∧
      ∃ (r : LineFrame D (Over.mk d.toCurve)) (s' : ρ.F.obj (op (Over.mk d.toCurve))),
        DiscCover.discMap ξ ≫ Spec.map (ofHom (invariantScalarMap k Ω P)) =
          (E.baseCoords (r.restrict (discMap d (RingHom.id Ω)))
            (ρ.F.map (discMap d (RingHom.id Ω)).op s')
            (discPoint d (RingHom.id Ω) spec_id_comp p)).left ≫ pullback.fst _ _ := by
    by_cases hx : x ∈ S
    · obtain ⟨ξ, d, hdx, hj, hframe⟩ := hbad x ((hS x).mp hx)
      exact ⟨ξ, d, hdx, fun _ => hj, hframe⟩
    · obtain ⟨ξ, d, hdx, hframe⟩ := hex x
      exact ⟨ξ, d, hdx, fun h => (hx h).elim, hframe⟩
  choose ξ d hdx hj hframe using atPoint
  have hξ (x : I) : IsSectionArc E p x (ξ x) := ⟨d x, hdx x, hframe x⟩
  obtain ⟨hn, hpos, hfin, c, hc, hlie, hsub, hadd⟩ := hsum ξ hξ
  have localFactor (x : S) : ∃ Q, IsPicardDiscKernel ((CommGroupScheme.baseChange (d x).map).map j) Q ∧
      topologicalKrullDim Q.X.left = (Local.lieDefectDimension (ξ x) : WithBot ℕ∞) :=
    PicardDisc.local_dimension β hΩ (ξ x) (hn x) _ (hj x x.property)
  choose Q hQ hdim using localFactor
  refine ⟨S, ξ, hfin, d, c, Q, hS, hpos, ?_, fun x => ⟨hj x x.property, hQ x, hdim x⟩,
    hlie, hsub, hadd, fun deg => cameralConductorDegree E p deg ξ S hξ hn hpos _ c hadd, ?_⟩
  · intro x
    refine ⟨hdx x, hframe x, ?_, hn x, hc x⟩
    obtain ⟨r, s', heq⟩ := hframe x
    let f := Spec.map (ofHom (PowerSeries.map (RingHom.id Ω))) ≫ (d x).toCurve
    let r' := r.restrict (discMap (d x) (RingHom.id Ω))
    let s'' := ρ.F.map (discMap (d x) (RingHom.id Ω)).op s'
    let q := discPoint (d x) (RingHom.id Ω) spec_id_comp p
    obtain ⟨u, hu⟩ := (hs (Over.mk f)).surjective s''
    rw [← FormalDisc.extend_id (d x)]
    exact DiscCover.framed_square E H σ hσ f r' s'' q (ξ x) heq s F hf u hu
  · intro hp
    obtain ⟨G, ⟨e⟩⟩ := hp hJ hH hJs hHs (regularOpen X rs p) hi S hS Q
      (fun x => ⟨d x, hdx x, hQ x⟩)
    have hA (x : S) : IsAffineHom (Q x).X.hom := by
      obtain ⟨_, _, _, _, _, hax, -⟩ := hQ x
      exact hax
    have hT (x : S) : Smooth (Q x).X.hom := by
      obtain ⟨_, _, _, _, _, _, hsx, -⟩ := hQ x
      exact hsx
    let e' := (Grp.forget _).mapIso e
    refine ⟨G, ⟨e⟩, ?_, ?_⟩
    · have : MorphismProperty.ContainsIdentities (@Smooth : MorphismProperty Scheme.{u}) :=
        ⟨fun _ => inferInstance⟩
      exact (MorphismProperty.overObj (@Smooth : MorphismProperty Scheme.{u})).prop_of_iso e'.symm
        (prop_pi_hom @Smooth Q hT)
    · refine (((Over.forget _).mapIso e').hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans ?_
      change Δ Ω b = ∑ x ∈ S, Local.lieDefectDimension (ξ x) at hlie
      rw [hlie, ← Finset.sum_coe_sort]
      exact PicardDisc.product_dimension Q hA hT (fun x => Local.lieDefectDimension (ξ x)) hdim

end Langlands.Ngo.Hitchin
