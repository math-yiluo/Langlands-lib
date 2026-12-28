import Langlands.Endoscopy.Weighted.TorusPositiveProof
import Langlands.Endoscopy.Weighted.TwistedJordan
import Langlands.Analysis.Local.CompactOpenIndexHaarProof
import Langlands.GroupScheme.IntegralModel.CongruenceProP

/-! # The positive part of a compact subgroup -/

noncomputable section
open Filter CategoryTheory AlgebraicGeometry
open scoped Topology ValuativeRel CategoryTheory.MonObj
open Langlands.Cohomology Langlands.Ngo.Nonstandard Langlands.GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Endoscopy.Weighted.CentralProjection
open private tendsto_pow_of_proP proP_of_tendsto_pow from Langlands.Endoscopy.Weighted.TorusPositiveProof

variable {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ} {U : Subgroup G}

/-- The topologically unipotent points of a subgroup, when they form a subgroup. -/
structure PositiveLevel (p : ℕ) (U : Subgroup G) where
  level : Subgroup G
  mem : ∀ x : G, x ∈ level ↔ x ∈ U ∧ IsTopUnipotent p x

namespace PositiveLevel

variable (D : PositiveLevel p U)

theorem le : D.level ≤ U := fun x hx => ((D.mem x).mp hx).1

theorem unipotent {x : G} (hx : x ∈ D.level) : IsTopUnipotent p x :=
  ((D.mem x).mp hx).2

/-- The order of the quotient by the positive part when the index is finite. -/
def order : ℕ := D.level.relIndex U

variable [IsTopologicalGroup G]

def of_commute (p : ℕ) (U : Subgroup G) (h : ∀ x ∈ U, ∀ y ∈ U, Commute x y) :
    PositiveLevel p U where
  level := {
    carrier := {x | x ∈ U ∧ IsTopUnipotent p x}
    one_mem' := ⟨U.one_mem, by
      simp [IsTopUnipotent]
      exact tendsto_const_nhds⟩
    mul_mem' := by
      rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      refine ⟨U.mul_mem hx hy, ?_⟩
      unfold IsTopUnipotent at *
      simpa only [(h x hx y hy).mul_pow, one_mul] using hx'.mul hy'
    inv_mem' := by
      rintro x ⟨hx,hx'⟩
      refine ⟨U.inv_mem hx, ?_⟩
      unfold IsTopUnipotent at *
      simpa only [inv_pow, inv_one] using hx'.inv }
  mem _ := Iff.rfl

omit [IsTopologicalGroup G] in
theorem prod {H : Type*} [Group H] [TopologicalSpace H] {V : Subgroup H}
    (E : PositiveLevel p V) (x : G × H) :
    x ∈ D.level.prod E.level ↔ x ∈ U.prod V ∧ IsTopUnipotent p x := by
  rw [Subgroup.mem_prod, Subgroup.mem_prod, D.mem, E.mem]
  have he : IsTopUnipotent p x ↔ IsTopUnipotent p x.1 ∧ IsTopUnipotent p x.2 := by
    unfold IsTopUnipotent
    exact ⟨fun h => ⟨h.fst_nhds,h.snd_nhds⟩, fun h => h.1.prodMk_nhds h.2⟩
  rw [he]
  tauto

variable [T2Space G]

theorem isOpen (J : OpenSubgroup G) (hj : IsProPSubgroup p J.toSubgroup) :
    IsOpen (D.level.subgroupOf U : Set U) := by
  refine Subgroup.isOpen_mono (H₁ := J.toSubgroup.subgroupOf U) ?_
    (Subgroup.subgroupOf_isOpen U _ J.isOpen)
  intro x hx
  exact (D.mem x.val).mpr ⟨x.property, tendsto_pow_of_proP hj hx⟩

theorem order_ne_zero (hc : IsCompact (U : Set G)) (J : OpenSubgroup G)
    (hj : IsProPSubgroup p J.toSubgroup) : D.order ≠ 0 := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hc
  have := Subgroup.quotient_finite_of_isOpen (D.level.subgroupOf U) (D.isOpen J hj)
  exact Subgroup.index_ne_zero_of_finite (H := D.level.subgroupOf U)

theorem proP [TotallyDisconnectedSpace G] (hc : IsCompact (U : Set G))
    (J : OpenSubgroup G) (hj : IsProPSubgroup p J.toSubgroup) : IsProPSubgroup p D.level := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hc
  have hclosed : IsClosed (D.level.subgroupOf U : Set U) :=
    OpenSubgroup.isClosed ⟨_, D.isOpen J hj⟩
  have hcomp := hclosed.isCompact.image (continuous_subtype_val : Continuous (Subtype.val : U → G))
  have he : Subtype.val '' (D.level.subgroupOf U : Set U) = (D.level : Set G) :=
    congrArg SetLike.coe (Subgroup.map_subgroupOf_eq_of_le D.le)
  rw [he] at hcomp
  exact proP_of_tendsto_pow hj.prime _ hcomp (fun _ hx => D.unipotent hx)

end PositiveLevel

section LocalField
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom A.X.hom] [LocallyOfFiniteType A.X.hom]
  (M : LocalFieldIntegralModel F A) {V : Subgroup (rationalPoints A)}

local instance points : TopologicalSpace (rationalPoints A) := by
  have := isAffine_of_isAffineHom A.X.hom
  exact rationalPointTopology F A.X
variable (D : PositiveLevel (ringChar 𝓀[F]) V)

include M in
theorem PositiveLevel.finite_order (hc : IsCompact (V : Set (rationalPoints A))) : D.order ≠ 0 := by
  have := isAffine_of_isAffineHom A.X.hom
  let := rationalPoint_isTopologicalGroup F A
  let := rationalPoint_t2Space F A
  exact D.order_ne_zero hc (M.localFieldCongruenceOpenSubgroup 1)
    (M.localField_isProP_congruenceSubgroupAt 1)

include M in
theorem PositiveLevel.pow_bijOn (hc : IsCompact (V : Set (rationalPoints A)))
    {n : ℕ} (hn : (ringChar 𝓀[F]).Coprime n) :
    Set.BijOn (fun x => x ^ n) (D.level : Set (rationalPoints A)) D.level := by
  have := isAffine_of_isAffineHom A.X.hom
  let := rationalPoint_isTopologicalGroup F A
  let := rationalPoint_t2Space F A
  let : TotallyDisconnectedSpace (rationalPoints A) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F A.X
  exact proPPower D.level _ _ (D.proP hc (M.localFieldCongruenceOpenSubgroup 1)
    (M.localField_isProP_congruenceSubgroupAt 1)) hn

end LocalField
end Langlands.Endoscopy.Weighted.CentralProjection
