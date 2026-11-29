import Langlands.Global.AdelicWeakConstantTermRestriction
import Mathlib.Order.CompactlyGenerated.Basic

/-! # Weak constant-term comparison on the norm-one subgroup -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints AdelicSubgroupPoints Automorphic.GroupSchemeFunctions HarishChandraSchwartz

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Λ" => ComplexCharacterParameter F (fam.P J)
local notation "Funs" => (A → ℂ)
local notation "NormFuns" => (A₁ → ℂ)
local notation "res" => LinearMap.funLeft ℂ ℂ ((↑) : A₁ → A)
local notation "p" => map F (fam.P J) G (fam.p J)

set_option maxHeartbeats 2500000 in
omit [IsAffineHom G.X.hom] in
private theorem subgroupConstantTerm_congr_normOne
    {U₀ : GroupScheme (Spec (CommRingCat.of F))} [IsAffine U₀.X.left] (j : U₀ ⟶ G)
    [IsClosedImmersion j.hom.hom.left] (hU : IsUnipotent U₀)
    {f g : Funs} (h : ∀ x : A₁, f x.val = g x.val) (x : A₁) :
    subgroupConstantTerm F j f x.val = subgroupConstantTerm F j g x.val := by
  let U := SubgroupFunctor.range j
  let N := adelicPoints F G U
  let : IsClosed (N : Set A) := isClosed_adelicPoints_range F G j
  have hRad (u : N) : u.val ∈ A₁ := by
    obtain ⟨v, hv⟩ : ∃ v : AdelicGroupPoints F U₀, map F U₀ G j v = u.val := u.property
    apply (characterLog_eq_zero_iff F G _).mp
    rw [← hv, characterLog_map, characterLog_eq_zero_of_isUnipotent hU, map_zero]
  let Q := AdelicSubgroupPoints.RationalQuotient F G U
  have hEq : (fun q : Q => f ((q.out : N).val * x.val)) =
      (fun q : Q => g ((q.out : N).val * x.val)) := by
    funext q
    let u : N := q.out
    exact h ((⟨u.val, hRad u⟩ : A₁) * x)
  exact congrArg (fun k : Q → ℂ => ∫ q, k q ∂normalizedRationalQuotientHaarMeasure F G U) hEq

/-- The ordinary constant term on the norm-one subgroup depends only on the function
on that subgroup, since the unipotent radical is contained in it. -/
theorem constantTerm_congr_normOne {f g : Funs} (h : ∀ x : A₁, f x.val = g x.val) (x : A₁) :
    fam.constantTerm J f x.val = fam.constantTerm J g x.val :=
  subgroupConstantTerm_congr_normOne (fam.iU J ≫ fam.p J)
    (fam.isUnipotentRadical J).1.isUnipotent h x

private theorem sum_filter_eq_of_sum_eq_of_generalized_eigenvalues
    {V : Type*} [AddCommGroup V] [Module ℂ V] (L : Module.End ℂ V)
    {I : Type*} (s t : Finset I) (u v : I → V) (z : I → ℂ) (r : ℝ)
    (hu : ∀ i ∈ s, u i ∈ L.maxGenEigenspace (z i))
    (hv : ∀ i ∈ t, v i ∈ L.maxGenEigenspace (z i))
    (h : ∑ i ∈ s, u i = ∑ i ∈ t, v i) :
    ∑ i ∈ s.filter (fun i => ‖z i‖ = r), u i = ∑ i ∈ t.filter (fun i => ‖z i‖ = r), v i := by
  classical
  let P : Set ℂ := {a | ‖a‖ = r}
  let W := ⨆ a ∈ P, L.maxGenEigenspace a
  let Z := ⨆ a ∈ Pᶜ, L.maxGenEigenspace a
  have hdis : Disjoint W Z := L.independent_maxGenEigenspace.disjoint_biSup_biSup disjoint_compl_right
  let u₀ := ∑ i ∈ s.filter (fun i => ‖z i‖ = r), u i
  let v₀ := ∑ i ∈ t.filter (fun i => ‖z i‖ = r), v i
  let u₁ := ∑ i ∈ s.filter (fun i => ‖z i‖ ≠ r), u i
  let v₁ := ∑ i ∈ t.filter (fun i => ‖z i‖ ≠ r), v i
  have hu₀ : u₀ ∈ W := W.sum_mem fun i hi =>
    le_iSup₂ (f := fun a _ => L.maxGenEigenspace a) (z i) (Finset.mem_filter.mp hi).2
      (hu i (Finset.mem_filter.mp hi).1)
  have hv₀ : v₀ ∈ W := W.sum_mem fun i hi =>
    le_iSup₂ (f := fun a _ => L.maxGenEigenspace a) (z i) (Finset.mem_filter.mp hi).2
      (hv i (Finset.mem_filter.mp hi).1)
  have hu₁ : u₁ ∈ Z := Z.sum_mem fun i hi =>
    le_iSup₂ (f := fun a _ => L.maxGenEigenspace a) (z i) (Finset.mem_filter.mp hi).2
      (hu i (Finset.mem_filter.mp hi).1)
  have hv₁ : v₁ ∈ Z := Z.sum_mem fun i hi =>
    le_iSup₂ (f := fun a _ => L.maxGenEigenspace a) (z i) (Finset.mem_filter.mp hi).2
      (hv i (Finset.mem_filter.mp hi).1)
  have heq : u₀ + u₁ = v₀ + v₁ := by
    dsimp only [u₀, v₀, u₁, v₁]
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not]
    exact h
  have hd : u₀ - v₀ = v₁ - u₁ := by
    calc
      _ = (u₀ + u₁) - (v₀ + u₁) := by abel
      _ = (v₀ + v₁) - (v₀ + u₁) := by rw [heq]
      _ = _ := by abel
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp hdis _ (W.sub_mem hu₀ hv₀)
    (hd.symm ▸ Z.sub_mem hv₁ hu₁))

variable {N d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (rho : MatrixRepresentation G (Fin N))

local instance normOneWeakPositiveSplitCommGroup : CommGroup (fam.positiveSplitComponent J) where
  toGroup := inferInstance
  mul_comm a b := Subtype.ext (fam.positiveSplitComponent_mul_comm J a.property b.property)

/-- Suppose two forms agree on norm-one points. If a positive parabolic shift in the
norm-one subgroup separates their unitary and other normalized exponents by absolute
value of the shift eigenvalue, the weak constant terms agree there as well. -/
def NormOneWeakConstantTermComparisonStatement : Prop :=
  ∀ {f g : Funs}, (∀ x : A₁, f x.val = g x.val) →
  ∀ (s t : Finset Λ) (u v : Λ → Funs),
    fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho J (fam.constantTerm J f) s u →
    fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho J (fam.constantTerm J g) t v →
  ∀ a : fam.positiveSplitComponent J, p a.val ∈ A₁ →
    (∀ lam, (lam ∈ s ∨ lam ∈ t) → (parameterRealPart F (fam.P J) lam = 0 ↔
      ‖parameterPower F (fam.P J) (lam + halfModulusParameter F (fam.P J)) a.val‖ =
        ‖fam.halfModulus J a.val‖)) →
    ∀ x : A₁, fam.unitaryExponentSum J s u x.val = fam.unitaryExponentSum J t v x.val

set_option maxHeartbeats 2200000 in
theorem normOneWeakConstantTermComparison :
    fam.NormOneWeakConstantTermComparisonStatement J hsmooth Kinf rho := by
  classical
  intro f g h s t u v hu hv a ha hsep x
  let b : A₁ := ⟨p a.val, ha⟩
  let S : Module.End ℂ NormFuns := LinearMap.funLeft ℂ ℂ (fun x => b * x)
  let T := fam.splitComponentRepresentation J a
  let z (lam : Λ) := parameterPower F (fam.P J) (lam + halfModulusParameter F (fam.P J)) a.val
  have hS : S.comp res = (res).comp T := by
    apply LinearMap.ext
    intro h
    funext x
    rfl
  have hGen {lam : Λ} {c : Funs} (hc : fam.HasExponent J lam c) : res c ∈ S.maxGenEigenspace (z lam) := by
    apply Module.End.mapsTo_genEigenspace_of_comp res hS
    exact (Module.End.mem_maxGenEigenspace _ _ _).mpr
      ((mem_jointGenEigenspace.mp (fam.mem_jointGenEigenspace_of_hasUnnormalizedExponent J
        ((fam.hasExponent_iff J lam c).mp hc))) a)
  have hsum : (∑ lam ∈ s, res (u lam)) = ∑ lam ∈ t, res (v lam) := by
    rw [← map_sum, ← map_sum, ← hu.sum_eq, ← hv.sum_eq]
    funext x
    exact fam.constantTerm_congr_normOne J h x
  have he := sum_filter_eq_of_sum_eq_of_generalized_eigenvalues S s t (res ∘ u) (res ∘ v) z
    ‖fam.halfModulus J a.val‖ (fun l hl => hGen (hu.exponent l hl))
      (fun l hl => hGen (hv.exponent l hl)) hsum
  have hs : s.filter (fun lam => parameterRealPart F (fam.P J) lam = 0) =
      s.filter (fun lam => ‖z lam‖ = ‖fam.halfModulus J a.val‖) :=
    Finset.filter_congr fun lam hl => hsep lam (Or.inl hl)
  have ht : t.filter (fun lam => parameterRealPart F (fam.P J) lam = 0) =
      t.filter (fun lam => ‖z lam‖ = ‖fam.halfModulus J a.val‖) :=
    Finset.filter_congr fun lam hl => hsep lam (Or.inr hl)
  unfold unitaryExponentSum
  rw [hs, ht]
  simpa only [Finset.sum_apply, Function.comp_apply, LinearMap.funLeft_apply] using congrFun he x

end Langlands.Global.StandardParabolicFamily
