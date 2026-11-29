import Langlands.Global.StandardChamberWeylRealization
import Langlands.Global.StandardChamberEuclideanModel
import Langlands.Global.GMFamilyFieldDescentAssembly
import Langlands.Geometry.Building.RealTorusDuality
import Langlands.Geometry.Building.RealTorusInvariantForm
import Langlands.GroupScheme.Rational.RelativeWeylRootPermutation
import Langlands.LinearAlgebra.GMFamilyCoxeterChambers
import Langlands.LinearAlgebra.GMFamilyWeylChambers

/-! # The chambers of `𝔞_P` and the Weyl sets: the proof

This file reduces `StandardChamberParametrizationStatement` to the abstract chamber geometry of
`Langlands.LinearAlgebra.GMFamilyWeylChambers`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped TensorProduct RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurTruncation ArthurParabolicSpaces Langlands.GMFamily Submodule

section Riesz

variable {F : Type} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (eV : V T ≃ₗ[ℝ] E)

/-- The Riesz vector in `E` of a real character `μ ∈ 𝔞_0^* = Vstar T`, for the pairing of `𝔞_0^*`
with `𝔞_0 = V T` read in the coordinates `eV`: `⟪ρ μ, x⟫ = ⟨μ, eV⁻¹ x⟩`. -/
def characterRieszVector (μ : Vstar T) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    (((pair T μ).comp eV.symm.toLinearMap).toContinuousLinearMap)

theorem inner_characterRieszVector (μ : Vstar T) (x : E) :
    ⟪characterRieszVector eV μ, x⟫ = pair T μ (eV.symm x) := by
  rw [characterRieszVector, InnerProductSpace.toDual_symm_apply]
  rfl

/-- The Riesz vector of a character `χ` is that of `1 ⊗ χ`. -/
theorem rootVectorIn_eq_characterRieszVector (χ : characterLattice T) :
    rootVectorIn eV χ = characterRieszVector eV ((1 : ℝ) ⊗ₜ[ℤ] χ) := by
  apply ext_inner_right ℝ
  intro x
  rw [inner_rootVectorIn, inner_characterRieszVector, eval_eq_pair]

/-- For a split torus the pairing is perfect, so a real character is determined by its Riesz
vector. -/
theorem characterRieszVector_injective (hT : IsSplitTorus T.toGrp) :
    Function.Injective (characterRieszVector (T := T) eV) := by
  intro μ μ' h
  have := isPerfPair_of_isSplitTorus hT
  apply (LinearMap.IsPerfPair.bijective_left (pair T)).1
  apply LinearMap.ext
  intro v
  rw [← eV.symm_apply_apply v, ← inner_characterRieszVector, h, inner_characterRieszVector]

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] {act : relativeWeylGroup i →* (E ≃ₗᵢ[ℝ] E)}

omit [IsAffineHom G.X.hom] in
theorem relativeWeylRealCharacterAction_inv_apply_apply (w : relativeWeylGroup i)
    (μ : Vstar T) :
    relativeWeylRealCharacterAction i w⁻¹ (relativeWeylRealCharacterAction i w μ) = μ := by
  rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

variable (hact : ∀ (w : relativeWeylGroup i) (x : V T),
  act w (eV x) = eV (relativeWeylRealAction i w x))
include hact

omit [FiniteDimensional ℝ E] [IsAffineHom G.X.hom] in
theorem symm_act_apply (w : relativeWeylGroup i) (x : E) :
    eV.symm (act w x) = relativeWeylRealAction i w (eV.symm x) := by
  conv_lhs => rw [← eV.apply_symm_apply x]
  rw [hact, eV.symm_apply_apply]

omit [IsAffineHom G.X.hom] in
/-- The Riesz vectors are equivariant: `ρ (w μ) = w (ρ μ)`. -/
theorem characterRieszVector_relativeWeyl (w : relativeWeylGroup i) (μ : Vstar T) :
    characterRieszVector eV (relativeWeylRealCharacterAction i w μ) =
      act w (characterRieszVector eV μ) := by
  apply ext_inner_right ℝ
  intro x
  rw [← inner_act_inv_right, inner_characterRieszVector, inner_characterRieszVector,
    symm_act_apply eV i hact, ← RealTorusSpace.pair_relativeWeyl i w⁻¹ (relativeWeylRealCharacterAction i w μ),
    relativeWeylRealCharacterAction_inv_apply_apply]

omit [IsAffineHom G.X.hom] in
/-- The Riesz vectors of the roots are equivariant: `r (w χ) = w (r χ)`. -/
theorem rootVectorIn_relativeWeylCharacterAction_eq_act (w : relativeWeylGroup i)
    (χ : characterLattice T) :
    rootVectorIn eV (relativeWeylCharacterAction i w χ) = act w (rootVectorIn eV χ) := by
  rw [rootVectorIn_eq_characterRieszVector, rootVectorIn_eq_characterRieszVector,
    ← characterRieszVector_relativeWeyl eV i hact, relativeWeylRealCharacterAction_tmul]

/-- The relative Weyl group permutes the Riesz vectors of the relative roots. -/
theorem act_mem_of_mem_rootVectors {R : Finset E}
    (hR : (R : Set E) = rootVectorIn eV '' relativeRoots i) (w : relativeWeylGroup i) {β : E}
    (hβ : β ∈ R) : act w β ∈ R := by
  have hβ' : β ∈ (R : Set E) := hβ
  rw [hR] at hβ'
  obtain ⟨α, hα, rfl⟩ := hβ'
  have h : act w (rootVectorIn eV α) ∈ (R : Set E) := by
    rw [hR, ← rootVectorIn_relativeWeylCharacterAction_eq_act eV i hact]
    exact ⟨_, (relativeWeylRootPermutation i w ⟨α, hα⟩).property, rfl⟩
  exact h

omit [IsAffineHom G.X.hom] in
/-- A Weyl element mapping `J` into `S` and with inverse mapping `S` into `J` realizes the sets
of Riesz vectors in the sense of `IsSimpleRootRealization`. -/
theorem isSimpleRootRealization_image {J S : Set (characterLattice T)} {u : relativeWeylGroup i}
    (hJS : ∀ α ∈ J, relativeWeylCharacterAction i u α ∈ S)
    (hSJ : ∀ α ∈ S, relativeWeylCharacterAction i u⁻¹ α ∈ J) :
    IsSimpleRootRealization act u (rootVectorIn eV '' J) (rootVectorIn eV '' S) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨α, hα, rfl⟩
    rw [← rootVectorIn_relativeWeylCharacterAction_eq_act eV i hact]
    exact ⟨_, hJS α hα, rfl⟩
  · rintro _ ⟨α, hα, rfl⟩
    rw [← rootVectorIn_relativeWeylCharacterAction_eq_act eV i hact]
    exact ⟨_, hSJ α hα, rfl⟩

omit [IsAffineHom G.X.hom] in
/-- Conversely, a realization of the sets of Riesz vectors maps the characters. -/
theorem forall_mem_of_isSimpleRootRealization (hT : IsSplitTorus T.toGrp)
    {J S : Set (characterLattice T)} {u : relativeWeylGroup i}
    (hw : IsSimpleRootRealization act u (rootVectorIn eV '' J) (rootVectorIn eV '' S)) :
    (∀ α ∈ J, relativeWeylCharacterAction i u α ∈ S) ∧
      ∀ α ∈ S, relativeWeylCharacterAction i u⁻¹ α ∈ J := by
  refine ⟨fun α hα => ?_, fun α hα => ?_⟩
  · obtain ⟨β, hβ, he⟩ := hw.1 _ ⟨α, hα, rfl⟩
    rw [← rootVectorIn_relativeWeylCharacterAction_eq_act eV i hact] at he
    rwa [← rootVectorIn_injective hT eV he]
  · obtain ⟨β, hβ, he⟩ := hw.2 _ ⟨α, hα, rfl⟩
    rw [← rootVectorIn_relativeWeylCharacterAction_eq_act eV i hact] at he
    rwa [← rootVectorIn_injective hT eV he]

end Riesz

section Transposes

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
  [Mono i.hom.hom.left] (ν : cocharacterLattice T)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (eV : V T ≃ₗ[ℝ] E)

omit [Mono i.hom.hom.left] in
/-- `𝔞_S` is the orthogonal complement of the span of the Riesz vectors of `S`. -/
theorem standardChamberSpace_eq (S : Set (characterLattice T)) :
    standardChamberSpace eV S = (span ℝ (rootVectorIn eV '' S))ᗮ := by
  ext x
  rw [mem_orthogonal_span_iff]
  simp only [standardChamberSpace, Submodule.mem_map, mem_rootAnnihilator,
    Set.forall_mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩ α hα
    rw [inner_rootVectorIn, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact hv α hα
  · intro h
    refine ⟨eV.symm x, fun α hα => ?_, by simp⟩
    rw [← inner_rootVectorIn]
    exact h hα

variable {act : relativeWeylGroup i →* (E ≃ₗᵢ[ℝ] E)}
  (hact : ∀ (w : relativeWeylGroup i) (x : V T),
    act w (eV x) = eV (relativeWeylRealAction i w x))

variable {i ν eV} in
/-- The restriction of `σ` to the torus is the action of `u`: then the transpose of `σ` is
`u⁻¹`. -/
theorem isParameterTranspose_iff (hact : ∀ (w : relativeWeylGroup i) (x : V T),
      act w (eV x) = eV (relativeWeylRealAction i w x))
    {J S : Set (characterLattice T)}
    (hinj : ∀ x ∈ standardChamberSpace eV J, ∀ x' ∈ standardChamberSpace eV J,
      (∀ y, pair T (restrictToTorus F i ν J y) (eV.symm x) =
        pair T (restrictToTorus F i ν J y) (eV.symm x')) → x = x')
    {σ : RealCharacterParameter F (Standard.parabolicScheme i ν J) →ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν S)} {u : relativeWeylGroup i}
    (hσ : ∀ y, restrictToTorus F i ν S (σ y) =
      relativeWeylRealCharacterAction i u (restrictToTorus F i ν J y))
    (hw : IsSimpleRootRealization act u (rootVectorIn eV '' J) (rootVectorIn eV '' S))
    {h hS : E} (hh : h ∈ standardChamberSpace eV J) (hhS : hS ∈ standardChamberSpace eV S) :
    IsParameterTranspose i ν eV J S σ h hS ↔ h = act u⁻¹ hS := by
  have key : ∀ y, pair T (restrictToTorus F i ν S (σ y)) (eV.symm hS) =
      pair T (restrictToTorus F i ν J y) (eV.symm (act u⁻¹ hS)) := by
    intro y
    rw [← inner_characterRieszVector, hσ, characterRieszVector_relativeWeyl eV i hact,
      ← inner_act_inv_right, inner_characterRieszVector]
  have hmem : act u⁻¹ hS ∈ standardChamberSpace eV J := by
    rw [standardChamberSpace_eq] at hhS ⊢
    exact hw.inv_apply_mem_orthogonal hhS
  unfold IsParameterTranspose
  simp only [key]
  constructor
  · intro H
    exact hinj _ hh _ hmem fun y => (H y).symm
  · rintro rfl y
    rfl

variable {i ν eV} in
omit [Mono i.hom.hom.left] in
/-- The coordinate vector of the restriction `α_S ∈ 𝔞_S` of a vector is its orthogonal
projection to `(span r(S))ᗮ`. -/
theorem coe_restrictedRoot_standardChamberSpace (S : Set (characterLattice T)) (e : E) :
    ((restrictedRoot (standardChamberSpace eV S) e : standardChamberSpace eV S) : E) =
      (span ℝ (rootVectorIn eV '' S))ᗮ.starProjection e := by
  have key : ∀ K : Submodule ℝ E, K = (span ℝ (rootVectorIn eV '' S))ᗮ →
      ((restrictedRoot K e : K) : E) = (span ℝ (rootVectorIn eV '' S))ᗮ.starProjection e := by
    rintro K rfl
    rfl
  exact key _ (standardChamberSpace_eq eV S)

variable {i ν eV} in
/-- With `σ` realized by `u`, the transpose image of `α_S` is `u⁻¹ (α_S)`. -/
theorem isSimpleRootTranspose_iff (hact : ∀ (w : relativeWeylGroup i) (x : V T),
      act w (eV x) = eV (relativeWeylRealAction i w x))
    {J S : Set (characterLattice T)}
    (hinj : ∀ x ∈ standardChamberSpace eV J, ∀ x' ∈ standardChamberSpace eV J,
      (∀ y, pair T (restrictToTorus F i ν J y) (eV.symm x) =
        pair T (restrictToTorus F i ν J y) (eV.symm x')) → x = x')
    {σ : RealCharacterParameter F (Standard.parabolicScheme i ν J) →ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν S)} {u : relativeWeylGroup i}
    (hσ : ∀ y, restrictToTorus F i ν S (σ y) =
      relativeWeylRealCharacterAction i u (restrictToTorus F i ν J y))
    (hw : IsSimpleRootRealization act u (rootVectorIn eV '' J) (rootVectorIn eV '' S))
    {α : characterLattice T} {v : E} :
    IsSimpleRootTranspose i ν eV J S σ α v ↔ v ∈ standardChamberSpace eV J ∧
      v = act u⁻¹ ((span ℝ (rootVectorIn eV '' S))ᗮ.starProjection (rootVectorIn eV α)) := by
  have hmem : (span ℝ (rootVectorIn eV '' S))ᗮ.starProjection (rootVectorIn eV α) ∈
      standardChamberSpace eV S := by
    rw [standardChamberSpace_eq]
    exact starProjection_apply_mem _ _
  unfold IsSimpleRootTranspose
  rw [coe_restrictedRoot_standardChamberSpace]
  constructor
  · rintro ⟨hv, ht⟩
    exact ⟨hv, (isParameterTranspose_iff hact hinj hσ hw hv hmem).mp ht⟩
  · rintro ⟨hv, he⟩
    exact ⟨hv, (isParameterTranspose_iff hact hinj hσ hw hv hmem).mpr he⟩

variable {i ν eV} in
/-- **The chamber of `(S, σ)`.** With `σ` realized by `u : J → S`, the points of the chamber
`σ⁻¹(𝔞_S^+)` are the points `u⁻¹ x`, `x` on the open face of type `r(S)` of the closed
chamber of `h₀`, whose simple roots `B` are the Riesz vectors of `Δ`. -/
theorem isStandardChamberPoint_iff (hact : ∀ (w : relativeWeylGroup i) (x : V T),
      act w (eV x) = eV (relativeWeylRealAction i w x)) (hT : IsSplitTorus T.toGrp)
    {R : Finset E} {h₀ : E} {Δ : Set (characterLattice T)}
    (hB : (positiveSimpleRoots R h₀ : Set E) = rootVectorIn eV '' Δ)
    {J S : Set (characterLattice T)}
    (hinj : ∀ x ∈ standardChamberSpace eV J, ∀ x' ∈ standardChamberSpace eV J,
      (∀ y, pair T (restrictToTorus F i ν J y) (eV.symm x) =
        pair T (restrictToTorus F i ν J y) (eV.symm x')) → x = x')
    {σ : RealCharacterParameter F (Standard.parabolicScheme i ν J) →ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν S)} {u : relativeWeylGroup i}
    (hσ : ∀ y, restrictToTorus F i ν S (σ y) =
      relativeWeylRealCharacterAction i u (restrictToTorus F i ν J y))
    (hw : IsSimpleRootRealization act u (rootVectorIn eV '' J) (rootVectorIn eV '' S))
    {h : E} :
    IsStandardChamberPoint i ν eV Δ J S σ h ↔
      ∃ x, IsSimpleFacePoint R h₀ (rootVectorIn eV '' S) x ∧ h = act u⁻¹ x := by
  constructor
  · rintro ⟨hh, hS, hhS, hpos, ht⟩
    refine ⟨hS, ⟨?_, ?_⟩, (isParameterTranspose_iff hact hinj hσ hw hh hhS).mp ht⟩
    · rw [standardChamberSpace_eq, mem_orthogonal_span_iff] at hhS
      exact hhS
    · intro b hb hbS
      have hb' : b ∈ (positiveSimpleRoots R h₀ : Set E) := hb
      rw [hB] at hb'
      obtain ⟨α, hα, rfl⟩ := hb'
      rw [inner_rootVectorIn]
      exact hpos α hα fun hαS => hbS ⟨α, hαS, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxS : x ∈ standardChamberSpace eV S := by
      rw [standardChamberSpace_eq, mem_orthogonal_span_iff]
      exact hx.1
    have hh : act u⁻¹ x ∈ standardChamberSpace eV J := by
      have hxS' := hxS
      rw [standardChamberSpace_eq] at hxS' ⊢
      exact hw.inv_apply_mem_orthogonal hxS'
    refine ⟨hh, x, hxS, fun α hα hαS => ?_,
      (isParameterTranspose_iff hact hinj hσ hw hh hxS).mpr rfl⟩
    rw [← inner_rootVectorIn]
    apply hx.2
    · rw [← Finset.mem_coe, hB]
      exact ⟨α, hα, rfl⟩
    · rintro ⟨β, hβ, he⟩
      exact hαS (rootVectorIn_injective hT eV he ▸ hβ)

end Transposes

/-- **The chambers of `𝔞_P` and the Weyl sets `Ω(P, S)`** (Arthur 1982, §§1–2, pp.1292–1298;
Lapid 2011, §8, p.328). Clause 5 uses the unshifted points `Y_Q = σ⁻¹(T_S)` and proves the
pointwise estimate underlying Lapid 2011, §7, (15), not the uniform cone bound (15) for
Arthur's affine points of p.1295. -/
theorem standardChamberParametrization : StandardChamberParametrizationStatement := by
  intro F _ _ G _ _ _ T i _ ν hG hi hν D π hπ E _ _ _ eV hW R hR Δ Ωr
  classical
  have hT : IsSplitTorus T.toGrp := hi.isSplitSubtorus.1
  have hact : ∀ (w : relativeWeylGroup i) (x : V T),
      weylIsometry i eV hW w (eV x) = eV (relativeWeylRealAction i w x) :=
    weylIsometry_apply i eV hW
  have hR' : IsRootSet R := isRootSet_of_eq i hi eV hW D hR
  have hh₀ : ∀ x ∈ R, ⟪x, genericPoint ν eV⟫ ≠ 0 := inner_genericPoint_ne_zero i ν hν eV hR
  have hB : (positiveSimpleRoots R (genericPoint ν eV) : Set E) = rootVectorIn eV '' Δ :=
    coe_positiveSimpleRoots_genericPoint i ν hi eV hR
  have hRW : ∀ (w : relativeWeylGroup i), ∀ β ∈ R, weylIsometry i eV hW w β ∈ R :=
    fun w _ hβ => act_mem_of_mem_rootVectors eV i hact hR w hβ
  obtain ⟨hfin, M, cs, hrt, hrefl, hlen, hsurj⟩ :=
    exists_weylIsometry_coxeterSystem i ν hG hi hν eV hW hR
  have hKF : ∀ (w : relativeWeylGroup i) (x : E), x ∈ chamberClosure R (genericPoint ν eV) →
      weylIsometry i eV hW w x ∈ chamberClosure R (genericPoint ν eV) →
        weylIsometry i eV hW w x = x :=
    fun w _ hx hwx => apply_eq_of_mem_chamberClosure
      hrt hrefl hlen w hx hwx
  have hdom : ∀ y : E, ∃ w : relativeWeylGroup i,
      weylIsometry i eV hW w y ∈ chamberClosure R (genericPoint ν eV) :=
    exists_apply_mem_chamberClosure hrt hrefl hsurj
  have hD : ∀ (w : relativeWeylGroup i) (H z : E), H ∈ chamberClosure R (genericPoint ν eV) →
      z ∈ chamberClosure R (genericPoint ν eV) →
        ⟪weylIsometry i eV hW w H, z⟫ ≤ ⟪H, z⟫ :=
    fun w _ _ hH hz => inner_apply_le_of_mem_chamberClosure
      hrt hrefl hlen w hH hz
  have hsub : ∀ S : ArthurTruncation.StandardIndex hG hi ν, S.roots ⊆ Δ :=
    fun S _ hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp S.2 hα)
  have hmemB : ∀ α ∈ simpleFinset ν hG hi,
      rootVectorIn eV α ∈ positiveSimpleRoots R (genericPoint ν eV) := by
    intro α hα
    rw [← Finset.mem_coe, hB]
    exact ⟨α, (mem_simpleFinset hG hi).mp hα, rfl⟩
  have hSB : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      rootVectorIn eV '' S.roots ⊆ positiveSimpleRoots R (genericPoint ν eV) := by
    rintro S _ ⟨α, hα, rfl⟩
    exact hmemB α (Finset.mem_powerset.mp S.2 hα)
  have hnot : ∀ (S : Set (characterLattice T)) (α : characterLattice T), α ∉ S →
      rootVectorIn eV α ∉ rootVectorIn eV '' S := by
    rintro S α hα ⟨β, hβ, he⟩
    exact hα (rootVectorIn_injective hT eV he ▸ hβ)
  have hinj : ∀ (S : ArthurTruncation.StandardIndex hG hi ν), ∀ x ∈ standardChamberSpace eV S.roots,
      ∀ x' ∈ standardChamberSpace eV S.roots,
      (∀ y, pair T (restrictToTorus F i ν S.roots y) (eV.symm x) =
        pair T (restrictToTorus F i ν S.roots y) (eV.symm x')) → x = x' :=
    fun S _ hx _ hx' h => eq_of_forall_pair_restrictToTorus_eq i ν hG hi hν eV (hsub S) hx hx' h
  have hρ : ∀ (S : ArthurTruncation.StandardIndex hG hi ν) y,
      characterRieszVector eV (restrictToTorus F i ν S.roots y) ∈
        (span ℝ (rootVectorIn eV '' S.roots))ᗮ := by
    intro S y
    rw [mem_orthogonal_span_iff]
    rintro _ ⟨α, hα, rfl⟩
    rw [real_inner_comm, inner_characterRieszVector]
    exact pair_restrictToTorus_rootVectorIn i ν hG hi hν eV hW D (hsub S) y hα
  have key : ∀ (J S : ArthurTruncation.StandardIndex hG hi ν), ∀ σ ∈ Ωr J S, ∃ u : relativeWeylGroup i,
      IsSimpleRootRealization (weylIsometry i eV hW) u (rootVectorIn eV '' J.roots)
        (rootVectorIn eV '' S.roots) ∧
      ∀ y, restrictToTorus F i ν S.roots (σ y) =
        relativeWeylRealCharacterAction i u (restrictToTorus F i ν J.roots y) := by
    rintro J S σ ⟨w, c, hwc, rfl⟩
    obtain ⟨u, hJS, hSJ, hσ⟩ :=
      exists_relativeWeyl_of_isWeylConjugation i ν hG hi hν (hsub J) (hsub S) (π S) (hπ S) hwc
    exact ⟨u, isSimpleRootRealization_image eV i hact hJS hSJ, hσ⟩
  refine ⟨hR', fun α hα => eV_corootVector i hi eV hW D hα, fun J => ?_⟩
  have hJB := hSB J
  have hstd := standardChamberSpace_eq eV J.roots
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 0. `𝔞_J` is a Levi space
  · rw [hstd]
    exact isLeviSpace_orthogonal_span hR' hh₀ hJB
  -- 1. Weyl realization
  · intro S σ hσ
    obtain ⟨u, -, hu⟩ := key J S σ hσ
    exact ⟨u, hu⟩
  -- 2. chambers: regularity
  · intro S σ hσ h hh
    obtain ⟨u, hu, hσu⟩ := key J S σ hσ
    obtain ⟨x, hx, rfl⟩ := (isStandardChamberPoint_iff hact hT hB (hinj J) hσu hu).mp hh
    rw [hstd]
    exact isRegular_inv_apply hR' hh₀ hRW hu hx
  -- positive roots
  · intro S σ hσ h h' hh hh'
    obtain ⟨u, hu, hσu⟩ := key J S σ hσ
    obtain ⟨x, hx, rfl⟩ := (isStandardChamberPoint_iff hact hT hB (hinj J) hσu hu).mp hh
    obtain ⟨x', hx', rfl⟩ := (isStandardChamberPoint_iff hact hT hB (hinj J) hσu hu).mp hh'
    exact posSet_inv_apply_eq hR' hh₀ hRW u hx hx'
  -- nonempty
  · intro S σ hσ
    obtain ⟨u, hu, hσu⟩ := key J S σ hσ
    obtain ⟨x, hx⟩ := exists_isSimpleFacePoint hR' hh₀ (hSB S)
    exact ⟨_, (isStandardChamberPoint_iff hact hT hB (hinj J) hσu hu).mpr ⟨x, hx, rfl⟩⟩
  -- every regular point lies in a chamber
  · intro h hh
    rw [hstd] at hh
    obtain ⟨w, S', hS'B, hw', hface⟩ := exists_realization_of_isRegular hR' hh₀ hRW hdom hJB hh
    let S : ArthurTruncation.StandardIndex hG hi ν :=
      ⟨(simpleFinset ν hG hi).filter (fun α => rootVectorIn eV α ∈ S'),
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
    have hSE : rootVectorIn eV '' S.roots = S' := by
      ext b
      constructor
      · rintro ⟨α, hα, rfl⟩
        exact (Finset.mem_filter.mp hα).2
      · intro hb
        have hb' : b ∈ (positiveSimpleRoots R (genericPoint ν eV) : Set E) := hS'B hb
        rw [hB] at hb'
        obtain ⟨α, hα, rfl⟩ := hb'
        exact ⟨α, Finset.mem_filter.mpr ⟨(mem_simpleFinset hG hi).mpr hα, hb⟩, rfl⟩
    rw [← hSE] at hw' hface
    obtain ⟨hJS, hSJ⟩ := forall_mem_of_isSimpleRootRealization eV i hact hT hw'
    obtain ⟨w', c, hwc, hσ⟩ :=
      exists_isWeylConjugation_of_relativeWeyl i ν hG hi hν (hsub J) (hsub S) (π S) (hπ S) w
        hJS hSJ
    refine ⟨S, _, ⟨w', c, hwc, rfl⟩, ?_⟩
    exact (isStandardChamberPoint_iff hact hT hB (hinj J) hσ hw').mpr
      ⟨_, hface, (act_inv_apply_apply w h).symm⟩
  -- a common chamber determines `S`
  · intro S S' σ hσ σ' hσ' h h' hh hh' hpos
    obtain ⟨u, hu, hσu⟩ := key J S σ hσ
    obtain ⟨u', hu', hσu'⟩ := key J S' σ' hσ'
    obtain ⟨x, hx, rfl⟩ := (isStandardChamberPoint_iff hact hT hB (hinj J) hσu hu).mp hh
    obtain ⟨x', hx', rfl⟩ := (isStandardChamberPoint_iff hact hT hB (hinj J) hσu' hu').mp hh'
    have hSS := (realization_unique hR' hh₀ hRW hKF (hSB S) (hSB S') hx hx' hpos).1
    exact Subtype.ext (Finset.coe_injective
      ((Set.image_injective.mpr (rootVectorIn_injective hT eV)) hSS))
  -- and `σ`
  · intro S σ hσ σ' hσ' h h' hh hh' hpos
    obtain ⟨u, hu, hσu⟩ := key J S σ hσ
    obtain ⟨u', hu', hσu'⟩ := key J S σ' hσ'
    obtain ⟨x, hx, rfl⟩ := (isStandardChamberPoint_iff hact hT hB (hinj J) hσu hu).mp hh
    obtain ⟨x', hx', rfl⟩ := (isStandardChamberPoint_iff hact hT hB (hinj J) hσu' hu').mp hh'
    have hz := (realization_unique hR' hh₀ hRW hKF (hSB S) (hSB S) hx hx' hpos).2
    apply LinearMap.ext
    intro y
    apply (parabolicSpacesComparison F G hG T i hi ν hν D S.roots (hsub S)).1
    rw [hσu, hσu']
    apply characterRieszVector_injective eV hT
    rw [characterRieszVector_relativeWeyl eV i hact, characterRieszVector_relativeWeyl eV i hact]
    have h1 := hz _ (hu.apply_mem_orthogonal (hρ J y))
    rw [act_inv_apply_apply] at h1
    exact ((congrArg (weylIsometry i eV hW u') h1).trans (act_apply_inv_apply _ _)).symm
  -- 3. simple roots
  · intro S σ hσ h hh v
    obtain ⟨u, hu, hσu⟩ := key J S σ hσ
    obtain ⟨x, hx, rfl⟩ := (isStandardChamberPoint_iff hact hT hB (hinj J) hσu hu).mp hh
    rw [mem_simpleRoots_iff hR' hh₀ hRW hJB hu hx hstd v]
    constructor
    · rintro ⟨b, hbB, hbS, hv⟩
      have hb' : b ∈ (positiveSimpleRoots R (genericPoint ν eV) : Set E) := hbB
      rw [hB] at hb'
      obtain ⟨α, hα, rfl⟩ := hb'
      refine ⟨α, Finset.mem_sdiff.mpr ⟨(mem_simpleFinset hG hi).mpr hα,
        fun hαS => hbS ⟨α, hαS, rfl⟩⟩, ?_⟩
      exact (isSimpleRootTranspose_iff hact (hinj J) hσu hu).mpr ⟨v.2, hv⟩
    · rintro ⟨α, hα, hv⟩
      obtain ⟨hαs, hαS⟩ := Finset.mem_sdiff.mp hα
      exact ⟨rootVectorIn eV α, hmemB α hαs, hnot _ α hαS,
        ((isSimpleRootTranspose_iff hact (hinj J) hσu hu).mp hv).2⟩
  -- distinct simple roots
  · intro S σ hσ α hα β hβ v hvα hvβ
    obtain ⟨u, hu, hσu⟩ := key J S σ hσ
    obtain ⟨hαs, hαS⟩ := Finset.mem_sdiff.mp hα
    obtain ⟨hβs, -⟩ := Finset.mem_sdiff.mp hβ
    have e := ((isSimpleRootTranspose_iff hact (hinj J) hσu hu).mp hvα).2.symm.trans
      ((isSimpleRootTranspose_iff hact (hinj J) hσu hu).mp hvβ).2
    exact rootVectorIn_injective hT eV (eq_of_starProjection_eq hR' hh₀ (hSB S) (hmemB α hαs)
      (hmemB β hβs) (hnot _ α hαS) ((weylIsometry i eV hW u⁻¹).injective e))
  -- 4. walls
  · intro S S₂ σ hσ σ₂ hσ₂ h h₂ v hh hh₂ hadj α hα hv y hy
    obtain ⟨u, hu, hσu⟩ := key J S σ hσ
    obtain ⟨u₂, hu₂, hσu₂⟩ := key J S₂ σ₂ hσ₂
    obtain ⟨x, hx, rfl⟩ := (isStandardChamberPoint_iff hact hT hB (hinj J) hσu hu).mp hh
    obtain ⟨x₂, hx₂, rfl⟩ := (isStandardChamberPoint_iff hact hT hB (hinj J) hσu₂ hu₂).mp hh₂
    obtain ⟨hαs, -⟩ := Finset.mem_sdiff.mp hα
    have hv' := ((isSimpleRootTranspose_iff hact (hinj J) hσu hu).mp hv).2
    have hfix := apply_inv_apply_eq_of_isAdjacentAlong hR' hh₀ hRW hKF (hSB S) hu hx
      (isSimpleFacePoint_mem_chamberClosure hx₂) hstd hadj.2.2 (hmemB α hαs) hv'
    have hαR : α ∈ relativeRoots i :=
      mem_relativeRoots_of_mem_simple i ν ((mem_simpleFinset hG hi).mp hαs)
    have hne : rootVectorIn eV α ≠ 0 := fun h0 =>
      hh₀ _ (mem_of_mem_positiveSimpleRoots (hmemB α hαs)) (by rw [h0, inner_zero_left])
    have hc0 : (2 / ‖rootVectorIn eV α‖ ^ 2 : ℝ) ≠ 0 :=
      div_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
    have hsymm : eV.symm (rootVectorIn eV α) =
        (2 / ‖rootVectorIn eV α‖ ^ 2)⁻¹ • corootVector D α := by
      rw [← eV.symm_apply_apply (corootVector D α), eV_corootVector i hi eV hW D hαR, map_smul,
        smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hwall : ⟪rootVectorIn eV α,
        characterRieszVector eV (restrictToTorus F i ν S.roots (σ y))⟫ = 0 := by
      rw [real_inner_comm, inner_characterRieszVector, hsymm, map_smul, hy, smul_zero]
    rw [hσu, characterRieszVector_relativeWeyl eV i hact] at hwall
    have hmem : weylIsometry i eV hW u
        (characterRieszVector eV (restrictToTorus F i ν J.roots y)) ∈
          (span ℝ (insert (rootVectorIn eV α) (rootVectorIn eV '' S.roots)))ᗮ := by
      rw [mem_orthogonal_span_iff]
      rintro b (rfl | hb)
      · exact hwall
      · exact (mem_orthogonal_span_iff.mp (hu.apply_mem_orthogonal (hρ J y))) b hb
    have h1 := hfix _ hmem
    rw [act_inv_apply_apply] at h1
    rw [hσu₂, hσu]
    apply characterRieszVector_injective eV hT
    rw [characterRieszVector_relativeWeyl eV i hact, characterRieszVector_relativeWeyl eV i hact]
    exact h1
  -- 5. the orthogonal set of `T`
  · intro H hH
    have hHc : eV H ∈ chamberClosure R (genericPoint ν eV) := by
      rw [mem_chamberClosure_iff]
      intro b hb
      have hb' : b ∈ (positiveSimpleRoots R (genericPoint ν eV) : Set E) := hb
      rw [hB] at hb'
      obtain ⟨α, hα, rfl⟩ := hb'
      rw [inner_rootVectorIn, LinearEquiv.symm_apply_apply]
      exact hH α hα
    obtain ⟨Y, hY, hYn, hYv⟩ :=
      exists_positiveOrthogonalSet hR' hh₀ hRW hKF hdom hD hJB hstd hHc
    refine ⟨Y, hY, fun Q _ => hYn Q, ?_⟩
    intro S σ hσ h hh
    obtain ⟨u, hu, hσu⟩ := key J S σ hσ
    obtain ⟨x, hx, rfl⟩ := (isStandardChamberPoint_iff hact hT hB (hinj J) hσu hu).mp hh
    have hYx := hYv u _ x (hSB S) hu hx
    refine ⟨fun y => ?_, fun α hα v hv => ?_⟩
    · rw [hYx, ← inner_characterRieszVector, inner_act_inv_right,
        ← characterRieszVector_relativeWeyl eV i hact, ← hσu,
        ← inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr (hρ S (σ y)),
        inner_characterRieszVector, LinearEquiv.symm_apply_apply]
    · obtain ⟨hαs, hαS⟩ := Finset.mem_sdiff.mp hα
      rw [((isSimpleRootTranspose_iff hact (hinj J) hσu hu).mp hv).2, hYx]
      have := inner_le_inner_inv_apply_starProjection (act := weylIsometry i eV hW) hR' hh₀
        (hSB S) hHc (hmemB α hαs) (hnot _ α hαS) u
      rwa [inner_rootVectorIn, LinearEquiv.symm_apply_apply] at this

end Langlands.Global
