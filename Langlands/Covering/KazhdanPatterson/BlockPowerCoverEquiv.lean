import Langlands.Covering.KazhdanPatterson.DeterminantPowerProduct

/-! # The two covers of the blockwise determinant-power subgroup

Two central cocycles that agree on pairs of elements of a subgroup `K` define isomorphic
extensions of `K`: the identity on coefficient and base coordinates is an isomorphism between the
full inverse images of `K`. If the coefficients have exponent dividing `e`, the product of the
determinant-twisted block cocycles (`blockInternalCocycle`) and the block cocycle of the Levi
(`blockLeviCocycle`) agree on the blockwise determinant-power subgroup. This gives the inverse
of the isomorphism `ι_β` of Kaplan–Lapid–Zou, §4.2. -/

namespace Langlands

open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

namespace CentralTwoCocycle

variable {G : Type*} [Group G] {A : Type*} [CommGroup A]

/-- If two central cocycles agree on pairs of elements of `K`, the identity on coordinates is an
isomorphism between the full inverse images of `K` in their extensions. -/
def preimageEquivOfEqOn (σ σ' : CentralTwoCocycle G A) (K : Subgroup G)
    (h : ∀ x ∈ K, ∀ y ∈ K, σ (x, y) = σ' (x, y)) :
    K.comap (projection σ) ≃* K.comap (projection σ') where
  toFun x := ⟨⟨x.1.left, x.1.right⟩, x.2⟩
  invFun x := ⟨⟨x.1.left, x.1.right⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply Subtype.ext
    apply NormalizedTwoCocycle.Extension.ext
    · change x.1.left * y.1.left * σ (x.1.right, y.1.right) =
        x.1.left * y.1.left * σ' (x.1.right, y.1.right)
      rw [h x.1.right x.2 y.1.right y.2]
    · rfl

variable (σ σ' : CentralTwoCocycle G A) (K : Subgroup G)
  (h : ∀ x ∈ K, ∀ y ∈ K, σ (x, y) = σ' (x, y))

@[simp]
theorem preimageEquivOfEqOn_left (x : K.comap (projection σ)) :
    (preimageEquivOfEqOn σ σ' K h x : σ'.Extension).left = (x : σ.Extension).left := rfl

@[simp]
theorem preimageEquivOfEqOn_right (x : K.comap (projection σ)) :
    (preimageEquivOfEqOn σ σ' K h x : σ'.Extension).right = (x : σ.Extension).right := rfl

@[simp]
theorem preimageEquivOfEqOn_symm_left (x : K.comap (projection σ')) :
    ((preimageEquivOfEqOn σ σ' K h).symm x : σ.Extension).left = (x : σ'.Extension).left := rfl

@[simp]
theorem preimageEquivOfEqOn_symm_right (x : K.comap (projection σ')) :
    ((preimageEquivOfEqOn σ σ' K h).symm x : σ.Extension).right = (x : σ'.Extension).right := rfl

/-- The isomorphism lies over the identity of the base group. -/
theorem projection_preimageEquivOfEqOn (x : K.comap (projection σ)) :
    projection σ' (preimageEquivOfEqOn σ σ' K h x) = projection σ x := rfl

/-- The isomorphism is the identity on coefficients. -/
theorem preimageEquivOfEqOn_inl (a : A) (ha : inl σ a ∈ K.comap (projection σ)) :
    (preimageEquivOfEqOn σ σ' K h ⟨inl σ a, ha⟩ : σ'.Extension) = inl σ' a := rfl

/-- The isomorphism preserves membership in the full inverse image of any subgroup `N` of the
base. -/
theorem mem_comap_preimageEquivOfEqOn_iff (N : Subgroup G) (x : K.comap (projection σ)) :
    (preimageEquivOfEqOn σ σ' K h x : σ'.Extension) ∈ N.comap (projection σ') ↔
      (x : σ.Extension) ∈ N.comap (projection σ) := Iff.rfl

end CentralTwoCocycle

namespace KazhdanPatterson

open GeneralLinear (BlockShape)

variable {F : Type*} [Field F] {A : Type*} [CommGroup A] {r : ℕ} (B : BlockShape r) (e : ℕ)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ) (hexp : ∀ a : A, a ^ e = 1)

include hexp in
/-- If the coefficients have exponent dividing `e`, the product of the determinant-twisted block
cocycles and the block cocycle of the Levi agree on the blockwise determinant-power subgroup: both
are the product of the untwisted block cocycles there. -/
theorem blockInternalCocycle_eq_blockLeviCocycle (x y : B.Levi F)
    (hx : x ∈ Subgroup.pi Set.univ fun i => determinantPowerSubgroup e (B.size i) F)
    (hy : y ∈ Subgroup.pi Set.univ fun i => determinantPowerSubgroup e (B.size i) F) :
    blockInternalCocycle B (fun i => (κ i).pointwiseMul (determinantTwist H c)) (x, y) =
      blockLeviCocycle B κ H c (x, y) := by
  let x' : BlockPowerLevi B e F := fun i => ⟨x i, hx i (Set.mem_univ i)⟩
  let y' : BlockPowerLevi B e F := fun i => ⟨y i, hy i (Set.mem_univ i)⟩
  have hL : blockLeviCocycle B κ H c (x, y) = blockPowerLeviCocycle B e κ H c (x', y') := rfl
  rw [hL, blockPowerLeviCocycle_apply B e κ H c hexp, blockInternalCocycle_apply]
  exact Finset.prod_congr rfl fun i _ =>
    blockPowerFactorCocycle_apply B e κ H c hexp i (x' i) (y' i)

/-- Kaplan–Lapid–Zou, §4.2, the isomorphism `ι_β⁻¹`: if the coefficients have exponent dividing
`e`, the identity on coordinates identifies the full inverse image of the blockwise
determinant-power subgroup in the extension of the product of the determinant-twisted block
cocycles with its full inverse image in the extension of the block cocycle of the Levi. -/
def blockPowerCoverEquiv :
    (Subgroup.pi Set.univ fun i => determinantPowerSubgroup e (B.size i) F).comap
        (projection (blockInternalCocycle B fun i => (κ i).pointwiseMul (determinantTwist H c))) ≃*
      (Subgroup.pi Set.univ fun i => determinantPowerSubgroup e (B.size i) F).comap
        (projection (blockLeviCocycle B κ H c)) :=
  CentralTwoCocycle.preimageEquivOfEqOn _ _ _ fun x hx y hy =>
    blockInternalCocycle_eq_blockLeviCocycle B e κ H c hexp x y hx hy

/-- `blockPowerCoverEquiv` preserves membership in the full inverse image of any subgroup of the
Levi, in particular of its centre. -/
theorem mem_comap_blockPowerCoverEquiv_iff (N : Subgroup (B.Levi F))
    (x : (Subgroup.pi Set.univ fun i => determinantPowerSubgroup e (B.size i) F).comap
        (projection (blockInternalCocycle B fun i => (κ i).pointwiseMul (determinantTwist H c)))) :
    (blockPowerCoverEquiv B e κ H c hexp x : (blockLeviCocycle B κ H c).Extension) ∈
        N.comap (projection (blockLeviCocycle B κ H c)) ↔
      (x : (blockInternalCocycle B fun i =>
        (κ i).pointwiseMul (determinantTwist H c)).Extension) ∈
        N.comap (projection (blockInternalCocycle B fun i =>
          (κ i).pointwiseMul (determinantTwist H c))) := Iff.rfl

/-- `blockPowerCoverEquiv` lies over the identity of the Levi. -/
theorem projection_blockPowerCoverEquiv
    (x : (Subgroup.pi Set.univ fun i => determinantPowerSubgroup e (B.size i) F).comap
        (projection (blockInternalCocycle B fun i => (κ i).pointwiseMul (determinantTwist H c)))) :
    projection (blockLeviCocycle B κ H c) (blockPowerCoverEquiv B e κ H c hexp x) =
      projection (blockInternalCocycle B fun i => (κ i).pointwiseMul (determinantTwist H c)) x :=
  rfl

/-- `blockPowerCoverEquiv` is the identity on coefficients. -/
theorem blockPowerCoverEquiv_inl (a : A)
    (ha : inl (blockInternalCocycle B fun i => (κ i).pointwiseMul (determinantTwist H c)) a ∈
      (Subgroup.pi Set.univ fun i => determinantPowerSubgroup e (B.size i) F).comap
        (projection (blockInternalCocycle B fun i =>
          (κ i).pointwiseMul (determinantTwist H c)))) :
    (blockPowerCoverEquiv B e κ H c hexp ⟨_, ha⟩ : (blockLeviCocycle B κ H c).Extension) =
      inl (blockLeviCocycle B κ H c) a := rfl

end KazhdanPatterson

end Langlands
