import Langlands.Covering.KazhdanPatterson.GenuinePrincipalSeries
import Langlands.Covering.KazhdanPatterson.TorusWeylTwist
import Langlands.GroupTheory.MaximalCommutativeSubgroup

/-! # Weyl transport and scalar evaluation for genuine principal series -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open GroupTheory (IsMaximalCommutative isMaximalCommutative_iff_centralizer_eq)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- The inducing data `Ω, ω'` of a genuine principal series, for the supplied cover topology
    and faithful coefficient character. -/
structure KPPrincipalSeriesCharacter
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) where
  subgroup : Subgroup (leviPreimage (BlockShape.singletons r) σ)
  maximal : IsMaximalCommutative subgroup
  character : subgroup →* ℂˣ
  continuous_character : letI := D.topology; Continuous character
  coefficient : ∀ a, character ⟨_, maximal.center_le
    (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)⟩ = ε.val a

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- The restriction of the inducing character to the centre of the covered torus. -/
def centralCharacter : Subgroup.center (leviPreimage (BlockShape.singletons r) σ) →* ℂˣ :=
  P.character.comp (Subgroup.inclusion P.maximal.center_le)

/-- The genuine torus representation attached to the inducing character. -/
def torusRepresentation : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (BlockShape.singletons r) :=
  genuineTorusInduction σ D ε P.subgroup
    (fun a => P.maximal.center_le (leviPreimageCoefficientInclusion_mem_center _ σ a))
    P.character P.coefficient

/-- The actual genuine normalized principal series of this character. -/
def principalSeries (hn : (n : F) ≠ 0) : KPGenuineSmoothRep.{u, u} σ D.topology ε :=
  kpGenuinePrincipalSeries σ D hn ε P.subgroup
    (fun a => P.maximal.center_le (leviPreimageCoefficientInclusion_mem_center _ σ a))
    P.character P.coefficient

/-- Evaluate at `x` in the normalized induction and at `1` in its torus value. -/
def scalarValue (hn : (n : F) ≠ 0) (f : letI := D.topology; (P.principalSeries hn).obj)
    (x : σ.Extension) : ℂ :=
  (f.val.val x).val.val 1

/-- Right translation of the actual principal series acts by right translation of its
    scalar value function. -/
theorem scalarValue_action (hn : (n : F) ≠ 0) (g x : σ.Extension) :
    letI := D.topology
    ∀ f : (P.principalSeries hn).obj,
      P.scalarValue hn ((P.principalSeries hn).obj.representation g f) x =
        P.scalarValue hn f (x * g) := fun _ => rfl

private theorem scalarEval_injective {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    (T : ClosedSemidirect.Triple G) (Ω : Subgroup T.M) (ω : Ω →* ℂˣ) :
    let τ := (Induction.smoothInductionFunctor Ω).obj (Rep.of (characterRepresentation ω))
    let χ := ClosedSemidirect.trivialRadicalCharacter T
    Function.Injective (fun (f : χ.normalizedInductionFunctor.obj τ) (x : G) =>
      (f.val.val x).val.val 1) := by
  intro τ χ f f' he
  have hcov (F : χ.normalizedInductionFunctor.obj τ) (m : T.M) (x : G) :
      (F.val.val (m.val * x)).val.val 1 =
        (T.halfModulus m : ℂ) * (F.val.val x).val.val m := by
    have h := χ.normalizedInductionFunctor_covariant τ F 1 m x
    have h' := congrArg (fun z : τ => z.val.val 1) h
    change (F.val.val (1 * m.val * x)).val.val 1 =
      (1 * (T.halfModulus m : ℂ)) * (F.val.val x).val.val (1 * m) at h'
    simpa only [one_mul] using h'
  apply Subtype.ext
  apply Subtype.ext
  funext x
  apply Subtype.ext
  apply Subtype.ext
  funext m
  have hm := congrFun he (m.val * x)
  exact mul_left_cancel₀ (T.halfModulus m).ne_zero ((hcov f m x).symm.trans (hm.trans (hcov f' m x)))

/-- Scalar evaluation determines the whole induced function. Evaluation at `m` in the
    torus value at `x` is obtained from the scalar value at `m * x` and the half modulus. -/
theorem scalarValue_injective (hn : (n : F) ≠ 0) :
    letI := D.topology
    Function.Injective (P.scalarValue hn) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  exact scalarEval_injective (kpParabolicTriple σ D hn (BlockShape.singletons r))
    P.subgroup P.character

private theorem isMaximalCommutative_comap {G : Type*} [Group G] {U : Subgroup G}
    (hU : IsMaximalCommutative U) (e : G ≃* G) : IsMaximalCommutative (U.comap e.toMonoidHom) := by
  have h := (isMaximalCommutative_iff_centralizer_eq U).mp hU
  apply (isMaximalCommutative_iff_centralizer_eq _).mpr
  ext x
  change x ∈ Subgroup.centralizer (U.comap e.toMonoidHom : Set G) ↔ e x ∈ U
  constructor
  · intro hx
    rw [← h]
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    have hy' : e.symm y ∈ (U.comap e.toMonoidHom : Set G) := by simpa using hy
    have hxy := Subgroup.mem_centralizer_iff.mp hx (e.symm y) hy'
    simpa only [map_mul, e.apply_symm_apply] using congrArg e hxy
  · intro hx
    rw [← h] at hx
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    apply e.injective
    exact (by simpa only [map_mul] using Subgroup.mem_centralizer_iff.mp hx (e y) hy)

/-- The Weyl pullback of `ω'`, on the conjugated inducing subgroup. The torus
    automorphism is conjugation by the inverse of the lift of the permutation matrix. -/
def weylTwist {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation r F w) : KPPrincipalSeriesCharacter σ D ε := by
  let e := torusPermutationConj σ hg
  let Ω := P.subgroup.comap e.toMonoidHom
  let toSource := (e.toMonoidHom.comp Ω.subtype).codRestrict P.subgroup (fun x => x.property)
  refine ⟨Ω, isMaximalCommutative_comap P.maximal e, P.character.comp toSource, ?_, ?_⟩
  · let : TopologicalSpace σ.Extension := D.topology
    let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    have h : Continuous (fun x : Ω => (e x.val : σ.Extension)) :=
      (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const
    exact P.continuous_character.comp (h.subtype_mk _ |>.subtype_mk _)
  · intro a
    rw [← P.coefficient a]
    apply congrArg P.character
    apply Subtype.ext (Subtype.ext ?_)
    change g⁻¹ * inl σ a * g = inl σ a
    have h := NormalizedTwoCocycle.Extension.conjugate_inl σ g⁻¹ a
    rw [inv_inv] at h
    exact h

/-- Restriction to the centre agrees with the Weyl action on central characters. -/
theorem centralCharacter_weylTwist {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation r F w) :
    (P.weylTwist hg).centralCharacter = kpWeylTwist σ hg P.centralCharacter :=
  rfl

end KPPrincipalSeriesCharacter

end Langlands.KazhdanPatterson
