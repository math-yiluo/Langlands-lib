import Langlands.AbelianScheme.ArtinianHodgeCotangent
import Langlands.AbelianScheme.ArtinianConstantCohomologyComposition
import Langlands.AbelianScheme.RationalHodgeMorphismLifting
import Langlands.AbelianScheme.LieRational

/-! # The Hodge step on a lift and its Lie evaluation -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.Scheme Langlands.Scheme.Modules
open Langlands.AbelianScheme.ConnectedEtaleRationalHomDescent
open Langlands.AlgebraicGeometry.Modules.CechResolution (zsmul_app_apply)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2100000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  {I : Ideal R} (hI : I * I = ⊥)
  {A B : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀] [Finite V.I₀]

local notation "q" => quotientBaseMap I

omit [IsArtinianRing R] [Algebra ℚ R] in
private theorem globalOneFormPullback_id (ω : RelativeOneFormSections A) :
    globalOneFormPullback (𝟙 A) ω = ω := by
  apply (globalOneFormsCotangentEquiv A).injective
  change (globalOneFormsAtIdentity A (globalOneFormPullback (𝟙 A) ω) :
      Γ(GroupScheme.cotangentAtIdentity A.toGrp, ⊤)) = globalOneFormsAtIdentity A ω
  rw [globalOneFormsAtIdentity_pullback,
    show groupHom (𝟙 A) = 𝟙 A.toGrp from rfl, GroupScheme.cotangentMap_id]
  rfl

/-- Corrected pullback for the reduction of an actual homomorphism
acts on the Hodge step by the actual pullback of global differentials. -/
theorem globalHodgeEquiv_deRhamPullback (a : A ⟶ B) (ω : RelativeOneFormSections B) :
    deRhamPullbackH1 (A := A) (B := B) hI U V ((baseChange q).map a)
      (globalHodgeEquiv B V ω).val = (globalHodgeEquiv A U (globalOneFormPullback a ω)).val := by
  let a₀ := (baseChange q).map a
  let m : quotientReduction A.X.hom I ⟶ B.X.left :=
    hom a₀ ≫ quotientReductionMap B.X.hom I
  let : CompactSpace A.X.left := QuasiCompact.compactSpace_of_compactSpace A.X.hom
  let W := Classical.choice (nonempty_reducedChartRefinement A.X.hom I hI m U V)
  let s := CompatibleDeRhamCharts.ofRefinement (A := A) (I := I) W.sourceIndex W.sourceLE
  let t : CompatibleDeRhamCharts a₀ W.cover V := ⟨W.targetIndex, W.targetLE⟩
  have hm : quotientReductionMap A.X.hom I ≫ hom a = m := (hom_baseChange_map_fst q a).symm
  have ha (i : W.cover.I₀) :
      coverOpens W.cover i ≤ hom a ⁻¹ᵁ coverOpens V (W.targetIndex i) := by
    let : Surjective (quotientReductionMap A.X.hom I) := quotientReductionMap_surjective A.X.hom I hI
    let O := coverOpens W.cover i
    let Z := coverOpens V (W.targetIndex i)
    have h : quotientReductionMap A.X.hom I ⁻¹ᵁ O ≤ m ⁻¹ᵁ Z := W.targetLE i
    rw [← hm, Scheme.Hom.comp_preimage] at h
    intro x hx
    obtain ⟨y, rfl⟩ := (quotientReductionMap A.X.hom I).surjective x
    exact h hx
  have hs (i : W.cover.I₀) :
      coverOpens W.cover i ≤ hom (𝟙 A) ⁻¹ᵁ coverOpens U (W.sourceIndex i) := by
    rw [hom_id, Scheme.Hom.id_preimage]
    exact W.sourceLE i
  apply (CompatibleDeRhamCharts.pullbackH1_ofRefinement_bijective (A := A) hI W.sourceIndex W.sourceLE).1
  change (s.pullbackH1 hI) (deRhamPullbackH1 hI U V a₀ _) =
    (s.pullbackH1 hI) _
  have ht : (s.pullbackH1 hI) (deRhamPullbackH1 hI U V a₀ (globalHodgeEquiv B V ω).val) =
      (t.pullbackH1 hI) (globalHodgeEquiv B V ω).val :=
    LinearMap.congr_fun (deRhamPullbackH1_on_refinement hI U V a₀ W) (globalHodgeEquiv B V ω).val
  rw [ht]
  let f := globalOneFormPullback a ω
  have hf :
      (s.pullbackH1 hI) (globalHodgeEquiv A U f).val =
        (globalHodgeEquiv A W.cover f).val := by
    have h := deRhamPullbackH1_baseChange_eq_ordinary hI W.cover U (𝟙 A) W.sourceIndex hs
    rw [(baseChange q).map_id A, deRhamPullbackH1_eq_of_compatible hI W.cover U _ s] at h
    rw [h, globalHodgeEquiv_pullback W.cover U (𝟙 A) W.sourceIndex hs, globalOneFormPullback_id]
  rw [hf]
  rw [← deRhamPullbackH1_eq_of_compatible hI W.cover V a₀ t,
    deRhamPullbackH1_baseChange_eq_ordinary hI W.cover V a W.targetIndex ha,
    globalHodgeEquiv_pullback W.cover V a W.targetIndex ha]

/-- Degree-one corrected pullback after reducing a rational map on the
thickening, restricted to the Hodge step. -/
def liftedHodgeRationalPullback (a : Hom0 A B) :
    hodgeF1 B.X.hom V →ₗ[R] hodgeF1 A.X.hom U :=
  ((deRhamRationalPullback (A := A) (B := B) hI U V (rationalBaseChangeHom q a)).comp
    (hodgeF1 B.X.hom V).subtype).codRestrict _
      (fun z => deRhamRationalPullback_maps_hodgeF1_of_map (A := A) (B := B) hI U V a z.val z.property)

theorem liftedHodgeRationalPullback_ofHom (a : A ⟶ B) (ω : RelativeOneFormSections B) :
    liftedHodgeRationalPullback hI U V (homToHom0 a) (globalHodgeEquiv B V ω) =
      globalHodgeEquiv A U (globalOneFormPullback a ω) := by
  apply Subtype.ext
  change deRhamRationalPullback hI U V (rationalBaseChangeHom q (homToHom0 a)) _ = _
  rw [rationalBaseChangeHom_homToHom0, deRhamRationalPullback_ofHom]
  exact globalHodgeEquiv_deRhamPullback hI U V a ω

/-- The value of a Hodge class on a Lie section, via its global one-form
and evaluation at the identity. -/
def hodgeLieEval (p : hodgeF1 A.X.hom U) (x : Γ(A.Lie, ⊤)) :=
  GroupScheme.lieEval A.toGrp ⊤ x
    (globalOneFormsAtIdentity A ((globalHodgeEquiv A U).symm p))

theorem hodgeLieEval_ofHom (a : A ⟶ B) (p : hodgeF1 B.X.hom V) (x : Γ(A.Lie, ⊤)) :
    hodgeLieEval U (liftedHodgeRationalPullback hI U V (homToHom0 a) p) x =
      hodgeLieEval V p ((lieMap a).app ⊤ x) := by
  obtain ⟨ω, rfl⟩ := (globalHodgeEquiv B V).surjective p
  rw [liftedHodgeRationalPullback_ofHom, hodgeLieEval, hodgeLieEval,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, globalOneFormsAtIdentity_pullback]
  exact (GroupScheme.lieMap_eval (groupHom a) ⊤ x (globalOneFormsAtIdentity B ω)).symm

omit [IsArtinianRing R] in
private theorem hodgeLieEval_zsmul_hodge (n : ℤ) (p : hodgeF1 A.X.hom U) (x : Γ(A.Lie, ⊤)) :
    hodgeLieEval U (n • p) x = n • hodgeLieEval U p x := by
  let F := (globalHodgeEquiv A U).symm.toLinearMap
  let G := globalOneFormsAtIdentity A
  let L := GroupScheme.lieEval A.toGrp ⊤ x
  calc
    hodgeLieEval U (n • p) x = L (G (F (n • p))) := rfl
    _ = L (G (n • F p)) := congrArg (fun z => L (G z)) (map_zsmul F n p)
    _ = L (n • G (F p)) :=
      congrArg (fun z : AffineCotangentSections A => L z) (map_zsmul G n (F p))
    _ = n • hodgeLieEval U p x := map_zsmul L n (G (F p))

omit [IsArtinianRing R] in
private theorem hodgeLieEval_zsmul_lie (n : ℤ) (p : hodgeF1 A.X.hom U) (x : Γ(A.Lie, ⊤)) :
    hodgeLieEval U p (n • x) = n • hodgeLieEval U p x := by
  unfold hodgeLieEval
  rw [map_zsmul (GroupScheme.lieEval A.toGrp ⊤) n x]
  rfl

variable {T : CommRingCat.{u}} [Algebra ℚ T] (β : Spec (CommRingCat.of R) ⟶ Spec T)

/-- In characteristic zero the Hodge evaluation comparison extends to
rational homomorphisms by clearing a denominator. -/
theorem hodgeLieEval_rational [IsDomain R] [CharZero R]
    (a : Hom0 A B) (p : hodgeF1 B.X.hom V) (x : Γ(A.Lie, ⊤)) :
    hodgeLieEval U (liftedHodgeRationalPullback hI U V a p) x =
      hodgeLieEval V p ((lieMap0 β a).app ⊤ x) := by
  obtain ⟨n, hn, f, hf⟩ := Rationalization.exists_integral_multiple a
  have hf' : homToHom0 f = n • a := hf
  have hC : liftedHodgeRationalPullback hI U V (homToHom0 f) p =
      n • liftedHodgeRationalPullback hI U V a p := by
    apply Subtype.ext
    change (deRhamRationalPullback hI U V) (rationalBaseChangeHom q (homToHom0 f)) p.val =
      n • (deRhamRationalPullback hI U V) (rationalBaseChangeHom q a) p.val
    rw [hf', map_zsmul, map_zsmul]
    exact map_zsmul (LinearMap.applyₗ p.val : (H1 B.X.hom V →ₗ[R] H1 A.X.hom U) →ₗ[R]
      H1 A.X.hom U) n _
  let := rationalLinearOverBase β
  have hL : lieMap f = n • lieMap0 β a := by
    rw [← lieMap0_ofHom β f, hf']
    exact map_zsmul (lieMap0Linear β A B) n a
  have h := hodgeLieEval_ofHom hI U V f p x
  rw [hC, hL, zsmul_app_apply, hodgeLieEval_zsmul_hodge, hodgeLieEval_zsmul_lie] at h
  let E := (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
  apply E.injective
  have h' := congrArg E h
  rw [map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R,
    smul_eq_mul, smul_eq_mul] at h'
  exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hn) h'

end Langlands.AbelianScheme
