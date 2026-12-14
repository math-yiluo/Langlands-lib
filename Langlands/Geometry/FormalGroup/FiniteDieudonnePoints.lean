import Langlands.Geometry.FormalGroup.CartierPairingBidual
import Langlands.Geometry.FormalGroup.FiniteDieudonneModule
import Mathlib.RingTheory.Nakayama

/-! # Covector-valued points of finite Dieudonné modules -/

noncomputable section

namespace Langlands.FiniteDieudonneModule

open WittCovector DieudonneCovectors.CartierDual DieudonneCovectors.CartierSeries

universe u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

local notation "W" => WittVector p k
local notation "E" => EventuallyZero p k k

/-- Finite length over the Witt ring implies a uniform bound on the p-exponent. -/
theorem exists_pow_kill {X : Type u} [AddCommGroup X] [Module (WittVector p k) X]
    (h : IsFiniteLength W X) : ∃ n : ℕ, ∀ x : X, (p : W)^n • x = 0 := by
  obtain ⟨hN,hA⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp h
  obtain ⟨n,hn⟩ := IsArtinian.range_smul_pow_stabilizes X (p : W)
  let U := LinearMap.range ((p : W)^n • LinearMap.id : X →ₗ[W] X)
  have he : U = ⊥ := by
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {(p : W)}) U
      (IsNoetherian.noetherian _)
    · intro x hx
      obtain ⟨y,rfl⟩ := (show x ∈ LinearMap.range ((p : W)^(n+1) • LinearMap.id : X →ₗ[W] X)
        by rw [← hn _ (Nat.le_succ n)]; exact hx)
      change (p : W) ^ (n + 1) • y ∈ _
      rw [pow_succ', mul_smul]
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) ⟨y,rfl⟩
    · rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top,
        (WittVector.irreducible p (k := k)).maximalIdeal_eq]
  exact ⟨n, fun x => (show (p : W)^n • x ∈ (⊥ : Submodule W X) from he ▸
    (show (p : W)^n • x ∈ U from ⟨x,rfl⟩))⟩

variable (M : FiniteDieudonneModule p k)

theorem killed : ∃ n : ℕ, ∀ x : M.X, p ^ n • x = 0 := by
  obtain ⟨n,h⟩ := exists_pow_kill M.finiteLength
  exact ⟨n, fun x => by rw [← Nat.cast_smul_eq_nsmul W, Nat.cast_pow, h]⟩

theorem element_killed (x : M.X) : ∃ n : ℕ, p^n • x = 0 := by
  obtain ⟨n,h⟩ := M.killed
  exact ⟨n,h x⟩

section Points

variable (B : Type u) [CommRing B] [Algebra k B] [CharP B p]

/-- Points with values in a test algebra, expressed as maps into full covectors. -/
def points : AddSubgroup (M.X →ₗ[W] Full p B) where
  carrier := {g | (∀ x, g (M.F x) = Full.frobenius (k := k) (g x)) ∧
    (∀ x, g (M.V x) = Full.verschiebung (k := k) (g x))}
  zero_mem' := ⟨fun _ => (map_zero _).symm, fun _ => (map_zero _).symm⟩
  add_mem' := by
    intro a b ha hb
    constructor
    · intro x
      rw [LinearMap.add_apply, ha.1, hb.1, LinearMap.add_apply, map_add]
    · intro x
      rw [LinearMap.add_apply, ha.2, hb.2, LinearMap.add_apply, map_add]
  neg_mem' := by
    intro a ha
    constructor
    · intro x
      rw [LinearMap.neg_apply, ha.1, LinearMap.neg_apply, map_neg]
    · intro x
      rw [LinearMap.neg_apply, ha.2, LinearMap.neg_apply, map_neg]

variable {M B} {N : FiniteDieudonneModule p k}

/-- Restrict covector-valued points along an intertwiner. -/
def precompose (f : M.Hom N) : N.points B →+ M.points B where
  toFun g := ⟨g.val.comp f.val,
    fun x => by rw [LinearMap.comp_apply, f.property.1, g.property.1, LinearMap.comp_apply],
    fun x => by rw [LinearMap.comp_apply, f.property.2, g.property.2, LinearMap.comp_apply]⟩
  map_add' _ _ := rfl
  map_zero' := rfl

end Points

theorem FV_nat (x : M.X) : M.F (M.V x) = p • x := by rw [M.FV, Nat.cast_smul_eq_nsmul]

theorem VF_nat (x : M.X) : M.V (M.F x) = p • x := by rw [M.VF, Nat.cast_smul_eq_nsmul]

/-- A point over the fractional Cartier series algebra from a field-covector dual form. -/
def seriesPoint (u : M.X →ₗ[W] E) : M.points (C p k) :=
  ⟨seriesEval M.F M.V M.FV_nat M.VF_nat (wittSums p k) M.element_killed u,
    seriesEval_F M.F M.V M.FV_nat M.VF_nat (wittSums p k) M.element_killed u,
    seriesEval_V M.F M.V M.FV_nat M.VF_nat (wittSums p k) M.element_killed u⟩

theorem seriesPoint_detect (u : M.X →ₗ[W] E) (hu : M.seriesPoint u = 0) : u = 0 :=
  seriesEval_detect M.F M.V M.FV_nat M.VF_nat (wittSums p k) M.element_killed u
    (congrArg Subtype.val hu)

variable {M} {N : FiniteDieudonneModule p k}

theorem precompose_seriesPoint (f : M.Hom N) (u : N.X →ₗ[W] E) :
    precompose f (N.seriesPoint u) = M.seriesPoint (u.comp f.val) := by
  apply Subtype.ext
  apply LinearMap.ext
  exact fun x => (seriesEval_comp N.F N.V N.FV_nat N.VF_nat (wittSums p k) N.element_killed
    M.F M.V M.FV_nat M.VF_nat M.element_killed f.val f.property.1 f.property.2 u x).symm

/-- Field-covector dual forms separate the elements of a finite length Witt module. -/
theorem dual_separates {X : Type u} [AddCommGroup X] [Module (WittVector p k) X]
    (h : IsFiniteLength W X) {x : X} (hx : ∀ u : X →ₗ[W] E, u x = 0) : x = 0 := by
  obtain ⟨n,hn⟩ := exists_pow_kill h
  have ht : Module.IsTorsion W X := fun y =>
    ⟨⟨(p : W)^n,mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (WittVector.p_nonzero p k))⟩,hn y⟩
  obtain ⟨hN,_⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp h
  obtain ⟨f,hf⟩ := torsionEmbedding W X ht
  obtain ⟨e,_⟩ := WittCovector.perfectFieldCovector p k
  apply hf
  rw [map_zero]
  apply LinearMap.ext
  intro y
  apply e.symm.injective
  change e.symm (f x y) = e.symm 0
  rw [map_zero]
  exact hx (e.symm.toLinearMap.comp (f.flip y))

/-- The submodule invisible to every point over the Cartier series ring. -/
def invisible (M : FiniteDieudonneModule p k) : Submodule W M.X :=
  ⨅ z : M.points (C p k), LinearMap.ker z.val

theorem mem_invisible {x : M.X} : x ∈ M.invisible ↔ ∀ z : M.points (C p k), z.val x = 0 := by
  simp only [invisible, Submodule.mem_iInf, LinearMap.mem_ker]

theorem points_separate (x : M.X) (hx : ∀ z : M.points (C p k), z.val x = 0) : x = 0 := by
  let U := M.invisible
  have hF (y : M.X) (hy : y ∈ U) : M.F y ∈ U := by
    apply mem_invisible.mpr
    intro z
    rw [z.property.1, mem_invisible.mp hy z, map_zero]
  have hV (y : M.X) (hy : y ∈ U) : M.V y ∈ U := by
    apply mem_invisible.mpr
    intro z
    rw [z.property.2, mem_invisible.mp hy z, map_zero]
  let S : FiniteDieudonneModule p k :=
    { X := U
      finiteLength := M.finiteLength.of_injective (f := U.subtype) Subtype.val_injective
      F := M.F.restrict hF
      V := M.V.restrict hV
      FV := fun y => Subtype.ext (M.FV y.val)
      VF := fun y => Subtype.ext (M.VF y.val) }
  let f : S.Hom M := ⟨U.subtype, fun _ => rfl, fun _ => rfl⟩
  apply dual_separates M.finiteLength
  intro u
  have hz : precompose f (M.seriesPoint u) = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    exact mem_invisible.mp (show (y : U).val ∈ M.invisible from y.property) (M.seriesPoint u)
  rw [precompose_seriesPoint] at hz
  exact DFunLike.congr_fun (S.seriesPoint_detect _ hz) (show S.X from ⟨x,mem_invisible.mpr hx⟩)

theorem seriesPoint_zero : M.seriesPoint 0 = 0 := by
  have h := seriesEval_add M.F M.V M.FV_nat M.VF_nat (wittSums p k) M.element_killed 0 0
  rw [zero_add] at h
  exact Subtype.ext (add_eq_left.mp h.symm)

/-- Injectivity on series points forces surjectivity on modules. -/
theorem surjective_of_precompose_injective (f : M.Hom N)
    (h : Function.Injective (precompose (B := C p k) f)) : Function.Surjective f.val := by
  intro y
  change y ∈ LinearMap.range f.val
  let U := LinearMap.range f.val
  apply (Submodule.Quotient.mk_eq_zero U).mp
  apply dual_separates (N.finiteLength.of_surjective (f := U.mkQ) U.mkQ_surjective)
  intro u
  have he : (u.comp U.mkQ).comp f.val = 0 := by
    apply LinearMap.ext
    intro x
    change u (Submodule.Quotient.mk (f.val x) : N.X ⧸ U) = 0
    rw [(Submodule.Quotient.mk_eq_zero U).mpr ⟨x,rfl⟩, map_zero]
  have hz : N.seriesPoint (u.comp U.mkQ) = 0 := by
    apply h
    rw [precompose_seriesPoint, he, seriesPoint_zero, map_zero]
  exact DFunLike.congr_fun (N.seriesPoint_detect _ hz) y

/-- Surjectivity on series points forces injectivity on modules. -/
theorem injective_of_precompose_surjective (f : M.Hom N)
    (h : Function.Surjective (precompose (B := C p k) f)) : Function.Injective f.val := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply points_separate x
  intro z
  obtain ⟨w,rfl⟩ := h z
  change w.val (f.val x) = 0
  rw [hx, map_zero]

end Langlands.FiniteDieudonneModule
