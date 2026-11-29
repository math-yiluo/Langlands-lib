import Langlands.Correspondence.Laumon.TameInertia

/-! # Coordinate tests for the tame inverse limit -/

namespace Langlands.Henniart.Laumon.TameRoots

variable {F : Type*} [Field F] {p : ℕ}

/-- The `n`-th component of a compatible family, valued in the unit group. -/
def unitComponent (ζ : TameRoots F p) (n : TameIndex p) : Fˣ :=
  (Subtype.val (p := fun x => x ∈ tameRootsSubgroup F p) ζ) n

@[simp] theorem unitComponent_coe (ζ : TameRoots F p) (n : TameIndex p) :
    (ζ.unitComponent n : F) = ζ.component n := rfl

/-- Equality of the unit components determines equality in the inverse limit. -/
@[ext] theorem ext {ζ ξ : TameRoots F p} (h : ∀ n, ζ.unitComponent n = ξ.unitComponent n) :
    ζ = ξ :=
  Subtype.ext (funext h)

/-- Each unit component lies in the group of roots of unity of its index. -/
theorem unitComponent_pow (ζ : TameRoots F p) (n : TameIndex p) :
    ζ.unitComponent n ^ n.val = 1 :=
  (show (ζ : tameRootsSubgroup F p).val ∈ tameRootsSubgroup F p from ζ.property).1 n

/-- The transition map is the power map along divisibility. -/
theorem unitComponent_compat (ζ : TameRoots F p) (n m : TameIndex p) (h : n.val ∣ m.val) :
    ζ.unitComponent m ^ (m.val / n.val) = ζ.unitComponent n :=
  (show (ζ : tameRootsSubgroup F p).val ∈ tameRootsSubgroup F p from ζ.property).2 n m h

section Topology

local instance : TopologicalSpace (Fˣ) := ⊥
local instance : DiscreteTopology (Fˣ) := ⟨rfl⟩

/-- Continuity into the inverse limit is continuity of each discrete unit component. -/
theorem continuous_iff_unitComponent {X : Type*} [TopologicalSpace X] (f : X → TameRoots F p) :
    Continuous f ↔ ∀ n, Continuous (fun x => (f x).unitComponent n) := by
  change @Continuous _ _ _ (TopologicalSpace.induced
    (fun ζ : TameRoots F p => fun n => ζ.unitComponent n) inferInstance) f ↔ _
  rw [continuous_induced_rng]
  exact continuous_pi_iff

/-- The inverse limit topology is Hausdorff. -/
instance : T2Space (TameRoots F p) :=
  T2Space.of_injective_continuous
    (f := fun ζ : TameRoots F p => fun n => ζ.unitComponent n)
    (fun _ _ h => ext (congrFun h))
    continuous_induced_dom

theorem continuous_unitComponent (n : TameIndex p) :
    Continuous (fun ζ : TameRoots F p => ζ.unitComponent n) :=
  (continuous_iff_unitComponent id).mp continuous_id n

/-- Multiplication and inversion are continuous for the inverse limit topology. -/
instance : IsTopologicalGroup (TameRoots F p) where
  continuous_mul := (continuous_iff_unitComponent _).mpr fun n =>
    ((continuous_unitComponent n).comp continuous_fst).mul
      ((continuous_unitComponent n).comp continuous_snd)
  continuous_inv := (continuous_iff_unitComponent _).mpr fun n =>
    (continuous_unitComponent n).inv

/-- A compatible family lies in a closed subset of the product of finite groups
of roots of unity. -/
instance : CompactSpace (TameRoots F p) := by
  change CompactSpace (↥(tameRootsSubgroup F p))
  apply isCompact_iff_compactSpace.mp
  let orders := Set.pi Set.univ (fun n : TameIndex p => (rootsOfUnity n.val F : Set Fˣ))
  let compat := ⋂ (n : TameIndex p) (m : TameIndex p) (_ : n.val ∣ m.val),
    {ζ : TameIndex p → Fˣ | ζ m ^ (m.val / n.val) = ζ n}
  have horders : IsCompact orders := isCompact_univ_pi fun n => by
    let : NeZero n.val := ⟨n.property.1.ne'⟩
    let : Finite ↥(rootsOfUnity n.val F : Set Fˣ) :=
      inferInstanceAs (Finite (rootsOfUnity n.val F))
    exact (Set.toFinite (rootsOfUnity n.val F : Set Fˣ)).isCompact
  have hcompat : IsClosed compat :=
    isClosed_iInter fun n => isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply m).pow _) (continuous_apply n)
  have heq : (tameRootsSubgroup F p : Set (TameIndex p → Fˣ)) = orders ∩ compat := by
    ext ζ
    simp [orders, compat, tameRootsSubgroup, Set.mem_pi, mem_rootsOfUnity]
  rw [heq]
  exact horders.inter_right hcompat

/-- The inverse limit is totally disconnected as a subspace of a product of
discrete spaces. -/
instance : TotallyDisconnectedSpace (TameRoots F p) :=
  inferInstanceAs (TotallyDisconnectedSpace (↥(tameRootsSubgroup F p)))

open scoped BigOperators in
/-- For prime `p`, a continuous map from a compact space onto every finite group of
roots of unity of order prime to `p` maps onto their inverse limit. -/
theorem surjective_of_unitComponents {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hp : p.Prime) {f : X → TameRoots F p} (hf : Continuous f)
    (h : ∀ (n : TameIndex p) (ζ : Fˣ), ζ ^ n.val = 1 →
      ∃ x, (f x).unitComponent n = ζ) : Function.Surjective f := by
  intro ζ
  let fibers : TameIndex p → Set X := fun n => {x | (f x).unitComponent n = ζ.unitComponent n}
  have hclosed (n : TameIndex p) : IsClosed (fibers n) :=
    isClosed_eq ((continuous_unitComponent n).comp hf) continuous_const
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed (fun s => by
    let m : TameIndex p := ⟨∏ n ∈ s, n.val,
      Finset.prod_pos (fun n _ => n.property.1),
      hp.prime.not_dvd_finsetProd (fun n _ => n.property.2)⟩
    obtain ⟨x, hxm⟩ := h m (ζ.unitComponent m) (ζ.unitComponent_pow m)
    refine ⟨x, Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn => ?_⟩
    have hnm : n.val ∣ m.val := Finset.dvd_prod_of_mem Subtype.val hn
    change (f x).unitComponent n = ζ.unitComponent n
    rw [← (f x).unitComponent_compat n m hnm, hxm, ζ.unitComponent_compat n m hnm])
  exact ⟨x, ext (fun n => Set.mem_iInter.mp hx n)⟩

end Topology

end Langlands.Henniart.Laumon.TameRoots
