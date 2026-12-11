import Langlands.Algebra.ComplexifiedCartan
import Langlands.Representation.Archimedean.ParabolicRootDecomposition
import Langlands.Representation.RealReductive.ComplexNilradical
import Langlands.Representation.RealReductive.MinimalIwasawaCurve
import Langlands.Representation.RealReductive.ParabolicCompactLevi

/-! # The complexified Lie algebra decomposition for a minimal parabolic -/

open scoped TensorProduct

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem baseChange_sup {L : Type*} [AddCommGroup L] [Module ℝ L]
    (A B : Submodule ℝ L) :
    (A ⊔ B).baseChange ℂ = A.baseChange ℂ ⊔ B.baseChange ℂ := by
  refine le_antisymm ?_ (sup_le (Submodule.baseChange_mono _ le_sup_left)
    (Submodule.baseChange_mono _ le_sup_right))
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp x.2
    change c ⊗ₜ[ℝ] (x : L) ∈ _
    rw [← hab, TensorProduct.tmul_add]
    exact Submodule.add_mem_sup (Submodule.tmul_mem_baseChange_of_mem c ha)
      (Submodule.tmul_mem_baseChange_of_mem c hb)
  | add z z' hz hz' => rw [map_add]; exact Submodule.add_mem _ hz hz'

private theorem disjoint_baseChange {L : Type*} [AddCommGroup L] [Module ℝ L]
    {A B : Submodule ℝ L} (h : Disjoint A B) :
    Disjoint (A.baseChange ℂ) (B.baseChange ℂ) := by
  let f := B.mkQ ∘ₗ A.subtype
  have hf : LinearMap.ker f = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    exact Subtype.ext (Submodule.disjoint_def.mp h a a.2
      ((Submodule.Quotient.mk_eq_zero B).mp ha))
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
  have hleft : g.baseChange ℂ ∘ₗ f.baseChange ℂ = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id]
  have hkill : B.mkQ ∘ₗ B.subtype = 0 := by
    ext b
    exact (Submodule.Quotient.mk_eq_zero B).mpr b.2
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hx : f.baseChange ℂ x = 0 := by
    rw [show f = B.mkQ ∘ₗ A.subtype from rfl, LinearMap.baseChange_comp,
      LinearMap.comp_apply, ← hy, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp, hkill, LinearMap.baseChange_zero, LinearMap.zero_apply]
  have hx0 : x = 0 := by
    have he := DFunLike.congr_fun hleft x
    rw [LinearMap.comp_apply, hx, map_zero, LinearMap.id_apply] at he
    exact he.symm
  rw [hx0, map_zero]

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

variable (P : ParabolicPair R)

local notation "L₀" => R.lieAlgebra
local notation "A₀" => P.splitLieSubalgebra

private def realNilradical : LieSubalgebra ℝ L₀ where
  toSubmodule := P.nilradical.comap R.lieAlgebra.incl.toLinearMap
  lie_mem' hx hy := P.mul_sub_mul_mem_nilradical hx hy

local notation "N₀" => P.realNilradical

private theorem realSplit_lie_eq_zero {a b : L₀} (ha : a ∈ A₀) (hb : b ∈ A₀) :
    ⁅a, b⁆ = 0 := by
  apply Subtype.ext
  change (a : 𝔸) * (b : 𝔸) - (b : 𝔸) * (a : 𝔸) = 0
  exact sub_eq_zero.mpr (P.commute _ ha _ hb)

private theorem realSplit_lie_mem_realNilradical {a x : L₀} (ha : a ∈ A₀) (hx : x ∈ N₀) :
    ⁅a, x⁆ ∈ N₀ :=
  P.lie_mem_nilradical ha hx

private def realSplitNilradical : LieSubalgebra ℝ L₀ where
  toSubmodule := (A₀).toSubmodule ⊔ (N₀).toSubmodule
  lie_mem' {x y} hx hy := by
    obtain ⟨a, ha, n, hn, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨b, hb, m, hm, rfl⟩ := Submodule.mem_sup.mp hy
    rw [add_lie, lie_add, lie_add, P.realSplit_lie_eq_zero ha hb, zero_add]
    refine Submodule.mem_sup_right ((N₀).add_mem (P.realSplit_lie_mem_realNilradical ha hm)
      ((N₀).add_mem ?_ ((N₀).lie_mem hn hm)))
    rw [← lie_skew n b]
    exact (N₀).neg_mem (P.realSplit_lie_mem_realNilradical hb hn)

/-- The complexified split abelian subalgebra `𝔞_ℂ`. -/
def complexSplitAlgebra : LieSubalgebra ℂ R.complexLieAlgebra :=
  (A₀).complexification

/-- The solvable Iwasawa subalgebra `𝔞_ℂ + 𝔫_ℂ` in the ambient Lie algebra. -/
def complexSplitNilradical : LieSubalgebra ℂ R.complexLieAlgebra :=
  P.realSplitNilradical.complexification

private theorem realSplitNilradical_isCompl (hP : P.IsMinimal) :
    IsCompl P.realSplitNilradical.toSubmodule R.realKAlgebra.toSubmodule := by
  constructor
  · refine Submodule.disjoint_def.mpr fun x hx hk => ?_
    obtain ⟨a, ha, n, hn, han⟩ := Submodule.mem_sup.mp hx
    have hneg : -(x : 𝔸) ∈ R.compactLieAlgebra := by
      rw [R.compactLieAlgebra_eq_map_realKAlgebra]
      exact ⟨-x, R.realKAlgebra.neg_mem hk, rfl⟩
    have hsum : -(x : 𝔸) + (a : 𝔸) + (n : 𝔸) = 0 := by
      rw [add_assoc, ← AddMemClass.coe_add, han, neg_add_cancel]
    obtain ⟨hx0, -, -⟩ := P.eq_zero_of_add_add_eq_zero hneg ha hn hsum
    exact Subtype.ext (neg_eq_zero.mp hx0)
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨z, hz, a, ha, n, hn, hzan⟩ := P.exists_eq_add_add hP x
    let a' : L₀ := ⟨a, P.splitPart_le ha⟩
    have hn' : n ∈ R.lieAlgebra := (iSup₂_le fun _ _ _ h => (Submodule.mem_inf.mp h).1 :
      P.nilradical ≤ R.lieAlgebra.toSubmodule) hn
    let n' : L₀ := ⟨n, hn'⟩
    let z' : L₀ := ⟨z, R.compactLieAlgebra_le_lieAlgebra hz⟩
    exact Submodule.mem_sup.mpr ⟨a' + n', Submodule.add_mem_sup ha hn,
      z', R.mem_realKAlgebra.mpr (R.dagger_eq_neg_of_mem_compactLieAlgebra hz),
      Subtype.ext (by change a + n + z = (x : 𝔸); rw [hzan]; abel)⟩

private theorem realSplit_disjoint_realNilradical :
    Disjoint (A₀).toSubmodule (N₀).toSubmodule := by
  refine Submodule.disjoint_def.mpr fun x hx hxn => Subtype.ext ?_
  exact Submodule.disjoint_def.mp P.disjoint_splitPart_nilradical _ hx hxn

/-- The complex Iwasawa subalgebra is the vector space sum of its split part and nilradical. -/
theorem complexSplitNilradical_toSubmodule :
    P.complexSplitNilradical.toSubmodule =
      P.complexSplitAlgebra.toSubmodule ⊔ P.complexNilradical.toSubmodule :=
  baseChange_sup _ _

theorem complexSplitAlgebra_le_complexSplitNilradical :
    P.complexSplitAlgebra ≤ P.complexSplitNilradical := by
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule, P.complexSplitNilradical_toSubmodule]
  exact le_sup_left

theorem complexNilradical_le_complexSplitNilradical :
    P.complexNilradical ≤ P.complexSplitNilradical := by
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule, P.complexSplitNilradical_toSubmodule]
  exact le_sup_right

/-- In the complexified Lie algebra the Iwasawa subalgebra complements the compact algebra. -/
theorem complexSplitNilradical_isCompl (hP : P.IsMinimal) :
    IsCompl P.complexSplitNilradical.toSubmodule R.kAlgebra.toSubmodule := by
  change IsCompl (P.realSplitNilradical.toSubmodule.baseChange ℂ)
    (R.realKAlgebra.toSubmodule.baseChange ℂ)
  have h := P.realSplitNilradical_isCompl hP
  exact ⟨disjoint_baseChange h.disjoint, by
    rw [codisjoint_iff, ← baseChange_sup, h.sup_eq_top, Submodule.baseChange_top]⟩

theorem complexSplitAlgebra_disjoint_complexNilradical :
    Disjoint P.complexSplitAlgebra.toSubmodule P.complexNilradical.toSubmodule :=
  disjoint_baseChange P.realSplit_disjoint_realNilradical

end ParabolicPair

end

end Langlands.RealReductive
