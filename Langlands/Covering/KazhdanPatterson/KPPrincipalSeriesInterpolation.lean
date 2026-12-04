import Langlands.Covering.KazhdanPatterson.KPSimpleIntertwiner
import Langlands.Covering.KazhdanPatterson.KPUnramifiedSections
import Langlands.Covering.KazhdanPatterson.CoverInductionGrowth
import Langlands.Covering.KazhdanPatterson.KPTorusInductionRank
import Langlands.Covering.KazhdanPatterson.CoverCasselmanSufficiency
import Langlands.Covering.KazhdanPatterson.TorusRestriction

/-! # Finite interpolation and unramified transport of scalar values

The genuine principal series is admissible, so the vectors fixed by an open subgroup are
determined, linearly, by their scalar values at finitely many points. The unramified Iwasawa
multiplier is covariant under the covered torus, invariant under the lifted upper unipotent
group and under the preimage of the integral subgroup; dividing by it identifies scalar
functions of the unramified twist with scalar functions of the original datum. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-! ### Admissibility and finite interpolation -/

section Interpolation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

include hn in
/-- The genuine torus representation of a principal-series datum is finite dimensional. -/
theorem finite_torusRepresentation : Module.Finite ℂ P.torusRepresentation.obj := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have h := rank_smoothFunctions_of_isMaximalCommutative σ D hn P.subgroup P.maximal P.character
    P.continuous_character
  have hlt : Module.rank ℂ
      (Induction.SmoothFunctions P.subgroup (characterRepresentation P.character)) < Cardinal.aleph0 := by
    rw [h]
    exact Cardinal.natCast_lt_aleph0
  exact Module.rank_lt_aleph0_iff.mp hlt

include hn in
/-- The genuine torus representation of a principal-series datum is admissible. -/
theorem isAdmissible_torusRepresentation :
    letI := D.topology; P.torusRepresentation.obj.IsAdmissible := by
  let : TopologicalSpace σ.Extension := D.topology
  have := P.finite_torusRepresentation hn
  exact ⟨P.torusRepresentation.obj.isSmooth, fun _ => inferInstance⟩

/-- The genuine principal series of a datum is admissible. -/
theorem isAdmissible_principalSeries :
    letI := D.topology; (P.principalSeries hn).obj.IsAdmissible :=
  letI := D.topology
  isAdmissible_kpNormalizedInduction σ D hn (BlockShape.singletons r) ε P.torusRepresentation
    (P.isAdmissible_torusRepresentation hn)

/-- Evaluation of the scalar value at a point, as a linear form. -/
def scalarValueLinear (x : σ.Extension) :
    (letI := D.topology; (P.principalSeries hn).obj) →ₗ[ℂ] ℂ where
  toFun f := P.scalarValue hn f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem scalarValueLinear_apply (x : σ.Extension)
    (f : letI := D.topology; (P.principalSeries hn).obj) :
    P.scalarValueLinear hn x f = P.scalarValue hn f x :=
  rfl

theorem scalarValue_sum {ι : Type*} (s : Finset ι)
    (f : ι → (letI := D.topology; (P.principalSeries hn).obj)) (x : σ.Extension) :
    P.scalarValue hn (∑ i ∈ s, f i) x = ∑ i ∈ s, P.scalarValue hn (f i) x :=
  map_sum (P.scalarValueLinear hn x) f s

theorem scalarValue_zero (x : σ.Extension) :
    P.scalarValue hn (0 : letI := D.topology; (P.principalSeries hn).obj) x = 0 :=
  map_zero (P.scalarValueLinear hn x)

/-- Finite interpolation: for an open subgroup `K` there are finitely many points `X` and
vectors `e x` such that every `K`-fixed vector is the combination of the `e x` with its scalar
values at the points of `X` as coefficients. -/
theorem exists_scalarValue_interpolation (K : letI := D.topology; OpenSubgroup σ.Extension) :
    ∃ (X : Finset σ.Extension) (e : σ.Extension → (letI := D.topology; (P.principalSeries hn).obj)),
      ∀ f : (letI := D.topology; (P.principalSeries hn).obj),
        (∀ k : K, (letI := D.topology; (P.principalSeries hn).obj.representation) k f = f) →
          f = ∑ x ∈ X, P.scalarValue hn f x • e x := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let V := (P.principalSeries hn).obj
  let W : Submodule ℂ V := fixedVectors V.representation K.toSubgroup
  have : Module.Finite ℂ W := (P.isAdmissible_principalSeries hn).2 K
  let ev (x : σ.Extension) : W →ₗ[ℂ] ℂ := (P.scalarValueLinear hn x).comp W.subtype
  let kerOf (X : Finset σ.Extension) : Submodule ℂ W := ⨅ x ∈ X, LinearMap.ker (ev x)
  have hmemKer (X : Finset σ.Extension) (w : W) : w ∈ kerOf X ↔ ∀ x ∈ X, ev x w = 0 := by
    simp only [kerOf, Submodule.mem_iInf, LinearMap.mem_ker]
  obtain ⟨_, ⟨X, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal (Set.range kerOf) ⟨_, ⟨∅, rfl⟩⟩
  have hall (w : W) (hw : w ∈ kerOf X) (y : σ.Extension) : ev y w = 0 := by
    have hle : kerOf (insert y X) ≤ kerOf X := by
      intro w' hw'
      rw [hmemKer] at hw' ⊢
      exact fun x hx => hw' x (Finset.mem_insert_of_mem hx)
    have heq : kerOf (insert y X) = kerOf X := by
      by_contra hne
      exact hmin _ ⟨insert y X, rfl⟩ (lt_of_le_of_ne hle hne)
    rw [← heq, hmemKer] at hw
    exact hw y (Finset.mem_insert_self y X)
  let E : W →ₗ[ℂ] (X → ℂ) := LinearMap.pi fun x => ev x
  have hE : LinearMap.ker E = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hw' : w ∈ kerOf X := by
      rw [hmemKer]
      intro x hx
      exact congrFun hw ⟨x, hx⟩
    have hv : (w : V) = 0 := P.scalarValue_injective hn (funext fun y => by
      rw [P.scalarValue_zero hn y]
      exact hall w hw' y)
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext hv)
  obtain ⟨L, hL⟩ := E.exists_leftInverse_of_injective hE
  refine ⟨X, fun x => if hx : x ∈ X then ((L (Pi.single ⟨x, hx⟩ 1) : W) : V) else 0, ?_⟩
  intro f hf
  have hfW : f ∈ W := (Representation.mem_invariants _ _).mpr fun k => hf ⟨k.1, k.2⟩
  let w : W := ⟨f, hfW⟩
  have h1 : L (E w) = w := LinearMap.congr_fun hL w
  have h2 : E w = ∑ x : X, ev x w • (Pi.single x (1 : ℂ) : X → ℂ) := by
    funext x
    simp [E, Finset.sum_apply, Pi.single_apply]
  calc f = (w : V) := rfl
    _ = ((L (E w) : W) : V) := by rw [h1]
    _ = ∑ x : X, ev x w • ((L (Pi.single x 1) : W) : V) := by
        rw [h2, map_sum, Submodule.coe_sum]
        simp only [map_smul, Submodule.coe_smul]
    _ = ∑ x ∈ X, P.scalarValue hn f x •
          (if hx : x ∈ X then ((L (Pi.single ⟨x, hx⟩ 1) : W) : V) else 0) := by
        rw [← Finset.sum_attach X]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [dite_eq_left x.property]
        rfl

end KPPrincipalSeriesCharacter

end Interpolation

/-! ### The unramified Iwasawa multiplier -/

section Multiplier

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) (z : Fin (s + 1) → ℂˣ)

theorem projection_mem_of_mem_kpIntegralOpenSubgroup {k : σ.Extension}
    (hk : k ∈ (letI := D.topology; kpIntegralOpenSubgroup σ D)) :
    projection σ k ∈ Conductor.integralSubgroup (ValuativeRel.valuation F).integer s :=
  hk

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The multiplier is covariant under the covered torus, by the unramified torus character. -/
theorem kpUnramifiedMultiplier_torus_mul (b : leviPreimage (BlockShape.singletons (s + 1)) σ)
    (y : σ.Extension) :
    kpUnramifiedMultiplier hϖ z ((b : σ.Extension) * y) =
      kpUnramifiedTorusCharacter hϖ σ z b * kpUnramifiedMultiplier hϖ z y := by
  rw [kpUnramifiedMultiplier, map_mul, ← diagonalUnits_kpTorusCoordinates σ b,
    kpUnramifiedIwasawaMultiplier_diagonalUnits_mul]
  rfl

/-- The multiplier is invariant under the lifted upper unipotent group. -/
theorem kpUnramifiedMultiplier_unipotent_mul {u : σ.Extension}
    (hu : u ∈ kpWhittakerSubgroup σ D hn) (y : σ.Extension) :
    kpUnramifiedMultiplier hϖ z (u * y) = kpUnramifiedMultiplier hϖ z y := by
  rw [kpUnramifiedMultiplier, map_mul, kpUnramifiedIwasawaMultiplier_unipotent_mul hϖ z _
    (kpParabolicRadical_projection_mem_upperUnipotent σ D hn _ hu)]
  rfl

/-- The multiplier is right invariant under the preimage of the integral subgroup. -/
theorem kpUnramifiedMultiplier_mul_integral (y : σ.Extension) {k : σ.Extension}
    (hk : k ∈ (letI := D.topology; kpIntegralOpenSubgroup σ D)) :
    kpUnramifiedMultiplier hϖ z (y * k) = kpUnramifiedMultiplier hϖ z y := by
  rw [kpUnramifiedMultiplier, map_mul,
    kpUnramifiedIwasawaMultiplier_mul_integral hϖ z _ (projection_mem_of_mem_kpIntegralOpenSubgroup hk)]
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The torus coordinates of the Weyl conjugate are the permuted torus coordinates. -/
theorem kpTorusCoordinates_torusPermutationConj {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F w)
    (b : leviPreimage (BlockShape.singletons (s + 1)) σ) :
    kpTorusCoordinates σ (torusPermutationConj σ hg b) = kpTorusCoordinates σ b ∘ w := by
  apply kpDiagonalUnits_injective
  rw [diagonalUnits_kpTorusCoordinates, torusPermutationConj_apply_coe, map_mul, map_mul, map_inv,
    hg, ← diagonalUnits_kpTorusCoordinates σ b]
  exact permutation_inv_conj_diagonalUnits w _

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The unramified torus character at a Weyl conjugate is the unramified torus character with
permuted parameters. -/
theorem kpUnramifiedTorusCharacter_torusPermutationConj {w : Equiv.Perm (Fin (s + 1))}
    {g : σ.Extension} (hg : projection σ g = permutation (s + 1) F w)
    (b : leviPreimage (BlockShape.singletons (s + 1)) σ) :
    kpUnramifiedTorusCharacter hϖ σ z (torusPermutationConj σ hg b) =
      kpUnramifiedTorusCharacter hϖ σ (z ∘ w.symm) b := by
  change kpUnramifiedDiagonalCharacter hϖ z (kpTorusCoordinates σ (torusPermutationConj σ hg b)) =
    kpUnramifiedDiagonalCharacter hϖ (z ∘ w.symm) (kpTorusCoordinates σ b)
  rw [kpTorusCoordinates_torusPermutationConj hg, kpUnramifiedDiagonalCharacter_apply,
    kpUnramifiedDiagonalCharacter_apply]
  refine Eq.trans ?_ (Equiv.prod_comp w
    (fun i => z (w.symm i) ^ Conductor.UnramifiedPrincipalSeries.ord hϖ (kpTorusCoordinates σ b i)))
  simp

namespace KPPrincipalSeriesCharacter

/-- A function on the cover with the left covariance of an unramified twist and right
invariance under an open subgroup is the multiplier times the scalar function of a vector of
the untwisted datum. -/
theorem exists_scalarValue_eq_multiplier_mul (Q : KPPrincipalSeriesCharacter σ D ε)
    (S : σ.Extension → ℂ)
    (hU : ∀ u ∈ kpWhittakerSubgroup σ D hn, ∀ y, S (u * y) = S y)
    (hΩ : ∀ (a : Q.subgroup) (y : σ.Extension),
      S (((a : leviPreimage (BlockShape.singletons (s + 1)) σ) : σ.Extension) * y) =
        (((kpTorusHalfModulus σ D hn a : NNReal) : ℝ) : ℂ) * (Q.character a : ℂ) *
          (kpUnramifiedTorusCharacter hϖ σ z a : ℂ) * S y)
    (K : letI := D.topology; OpenSubgroup σ.Extension)
    (hK : ∀ (k : K) (y : σ.Extension), S (y * k) = S y) :
    ∃ v : (letI := D.topology; (Q.principalSeries hn).obj),
      ∀ y, (kpUnramifiedMultiplier hϖ z y : ℂ) * Q.scalarValue hn v y = S y := by
  let : TopologicalSpace σ.Extension := D.topology
  let Φ := fun y : σ.Extension => (kpUnramifiedMultiplier (σ := σ) hϖ z y : ℂ)
  have hΦ : ∀ y, Φ y ≠ 0 := fun y => Units.ne_zero _
  obtain ⟨v, hv⟩ := Q.exists_scalarValue_eq hn (fun y => (Φ y)⁻¹ * S y)
    (fun u hu y => by
      simp only [Φ, kpUnramifiedMultiplier_unipotent_mul hϖ hn z hu, hU u hu])
    (fun a y => by
      simp only [Φ, kpUnramifiedMultiplier_torus_mul, Units.val_mul, hΩ]
      have h1 := Units.ne_zero (kpUnramifiedTorusCharacter hϖ σ z
        (a : leviPreimage (BlockShape.singletons (s + 1)) σ))
      field_simp)
    (K ⊓ kpIntegralOpenSubgroup σ D)
    (fun k y => by
      simp only [Φ, kpUnramifiedMultiplier_mul_integral hϖ z y k.property.2,
        hK ⟨k.1, k.property.1⟩ y])
  refine ⟨v, fun y => ?_⟩
  rw [hv]
  change Φ y * ((Φ y)⁻¹ * S y) = S y
  rw [← mul_assoc, mul_inv_cancel₀ (hΦ y), one_mul]

end KPPrincipalSeriesCharacter

end Multiplier

end Langlands.KazhdanPatterson
