import Langlands.Covering.KazhdanPatterson.BlockCocycle

/-! # The commutator of distinct blocks in the ambient cover -/

namespace Langlands.CentralTwoCocycle

attribute [local instance] trivialCoefficientAction

variable {G A : Type*} [Group G] [CommGroup A]

/-- The commutator with a lift of `g`, as a character on its centralizer. -/
def centralizerCommutatorCharacter (σ : CentralTwoCocycle G A) (g : G) :
    Subgroup.centralizer {g} →* A := by
  let S : Subgroup G := Subgroup.centralizer {g}
  let z : S := ⟨g, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  have hz : z ∈ Subgroup.center S := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp x.property)
  exact (σ.pullback S.subtype).centralCommutatorCharacter ⟨z, hz⟩

@[simp]
theorem centralizerCommutatorCharacter_apply (σ : CentralTwoCocycle G A)
    (g : G) (x : Subgroup.centralizer {g}) :
    σ.centralizerCommutatorCharacter g x = σ (g, x.val) / σ (x.val, g) := rfl

end Langlands.CentralTwoCocycle

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl)
open scoped BigOperators commutatorElement

attribute [local instance] trivialCoefficientAction

variable {r : ℕ} {F A : Type*} [Field F] [CommGroup A] (B : BlockShape r)

/-- Concatenate the unit coordinates of the diagonal matrices in the Levi blocks. -/
def blockDiagonalCoordinates (t : ∀ i : Fin B.length, Fin (B.size i) → Fˣ) : Fin r → Fˣ :=
  fun j => t (B.indexEquiv.symm j).1 (B.indexEquiv.symm j).2

private theorem blockDiagonalCoordinates_index (t : ∀ i : Fin B.length, Fin (B.size i) → Fˣ)
    (i : Fin B.length) (k : Fin (B.size i)) : blockDiagonalCoordinates B t (B.index i k) = t i k := by
  change t (B.indexEquiv.symm (B.indexEquiv ⟨i, k⟩)).1
    (B.indexEquiv.symm (B.indexEquiv ⟨i, k⟩)).2 = _
  rw [Equiv.symm_apply_apply]

/-- The ambient embedding of diagonals in the blocks is the concatenated diagonal. -/
theorem leviEmbedding_diagonalUnits (t : ∀ i : Fin B.length, Fin (B.size i) → Fˣ) :
    B.leviEmbedding F (fun i => diagonalUnits (t i)) = diagonalUnits (blockDiagonalCoordinates B t) := by
  apply Units.ext
  ext k l
  obtain ⟨⟨i, k⟩, rfl⟩ := B.indexEquiv.surjective k
  obtain ⟨⟨j, l⟩, rfl⟩ := B.indexEquiv.surjective l
  change B.leviEmbedding F _ (B.index i k) (B.index j l) =
    (diagonalUnits (blockDiagonalCoordinates B t)) (B.index i k) (B.index j l)
  by_cases hij : i = j
  · subst j
    rw [B.leviEmbedding_apply_same]
    change (Matrix.diagonal (fun a => (t i a : F))) k l =
      Matrix.diagonal (fun a => (blockDiagonalCoordinates B t a : F)) (B.index i k) (B.index i l)
    rw [Matrix.diagonal_apply, Matrix.diagonal_apply, blockDiagonalCoordinates_index]
    simp only [(B.index i).injective.eq_iff]
  · rw [B.leviEmbedding_apply_ne F _ _ _ hij]
    change 0 = Matrix.diagonal (fun a => (blockDiagonalCoordinates B t a : F))
      (B.index i k) (B.index j l)
    apply Eq.symm
    apply Matrix.diagonal_apply_ne
    intro h
    exact hij (congrArg Sigma.fst (B.indexEquiv.injective h))

/-- The embedding of the general linear group in a single standard Levi block. -/
def ambientBlock (i : Fin B.length) : GeneralLinear (B.size i) F →* GeneralLinear r F :=
  (B.leviEmbedding F).comp (leviBlockInclusion B i)

private theorem ambientBlock_commute {i j : Fin B.length} (hij : i ≠ j)
    (g : GeneralLinear (B.size i) F) (h : GeneralLinear (B.size j) F) :
    Commute (ambientBlock B i g) (ambientBlock B j h) := by
  have hc : Commute (Pi.mulSingle i g : B.Levi F) (Pi.mulSingle j h) :=
    Pi.mulSingle_commute (f := fun k : Fin B.length => GeneralLinear (B.size k) F) hij g h
  exact hc.map (B.leviEmbedding F)

private theorem ambientBlock_diagonalUnits (i : Fin B.length) (t : Fin (B.size i) → Fˣ) :
    ambientBlock B i (diagonalUnits t) = diagonalUnits (blockDiagonalCoordinates B (Pi.mulSingle i t)) := by
  have ht : leviBlockInclusion B i (diagonalUnits t) =
      fun j => diagonalUnits ((Pi.mulSingle i t : ∀ k : Fin B.length, Fin (B.size k) → Fˣ) j) := by
    funext j
    change (Pi.mulSingle i (diagonalUnits t) : B.Levi F) j = _
    by_cases h : j = i
    · subst j
      simp
    · simp [Pi.mulSingle_eq_of_ne h]
  change B.leviEmbedding F (leviBlockInclusion B i (diagonalUnits t)) = _
  rw [ht, leviEmbedding_diagonalUnits]

private theorem diagonalDeterminant_block_single (i : Fin B.length) (t : Fin (B.size i) → Fˣ) :
    diagonalDeterminant (blockDiagonalCoordinates B (Pi.mulSingle i t)) = determinant (diagonalUnits t) := by
  let t' : ∀ j : Fin B.length, Fin (B.size j) → Fˣ := Pi.mulSingle i t
  rw [determinant_diagonalUnits, diagonalDeterminant_apply, diagonalDeterminant_apply]
  calc
    _ = ∏ x : B.Index, t' x.1 x.2 :=
      (Fintype.prod_equiv B.indexEquiv (fun x : B.Index => t' x.1 x.2) _ (by
        rintro ⟨j, a⟩
        exact (blockDiagonalCoordinates_index B t' j a).symm)).symm
    _ = ∏ j, ∏ a, t' j a := Fintype.prod_sigma _
    _ = _ := by
      rw [Finset.prod_eq_single i]
      · simp [t']
      · intro j _ hj
        simp [t', Pi.mulSingle_eq_of_ne hj]
      · simp

variable (σ : CentralTwoCocycle (GeneralLinear r F) A) (H : Fˣ →* Fˣ →* A) (c : ℤ)

/-- The ratio of the two cocycle values for base points in two blocks. -/
def ambientBlockCocycleRatio (i j : Fin B.length)
    (g : GeneralLinear (B.size i) F) (h : GeneralLinear (B.size j) F) : A :=
  σ (ambientBlock B i g, ambientBlock B j h) / σ (ambientBlock B j h, ambientBlock B i g)

private theorem crossRatio_diagonals
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) {i j : Fin B.length} (hij : i ≠ j)
    (t : Fin (B.size i) → Fˣ) (u : Fin (B.size j) → Fˣ) :
    ambientBlockCocycleRatio B σ i j (diagonalUnits t) (diagonalUnits u) =
      H (determinant (diagonalUnits t)) (determinant (diagonalUnits u)) ^ (2 * c + 1) := by
  rw [ambientBlockCocycleRatio, ambientBlock_diagonalUnits B i t, ambientBlock_diagonalUnits B j u,
    hσ, hσ, ← torusCommutatorPairing_apply, torusCommutatorPairing_eq H hskew,
    diagonalDeterminant_block_single, diagonalDeterminant_block_single]
  suffices (∏ k, H (blockDiagonalCoordinates B (Pi.mulSingle i t) k)
      (blockDiagonalCoordinates B (Pi.mulSingle j u) k)) = 1 by rw [this, div_one]
  apply Finset.prod_eq_one
  intro k _
  obtain ⟨⟨l, a⟩, rfl⟩ := B.indexEquiv.surjective k
  change H (blockDiagonalCoordinates B (Pi.mulSingle i t) (B.index l a))
    (blockDiagonalCoordinates B (Pi.mulSingle j u) (B.index l a)) = 1
  rw [blockDiagonalCoordinates_index, blockDiagonalCoordinates_index]
  by_cases hk : l = i
  · subst l
    simp [Pi.mulSingle_eq_of_ne hij]
  · simp [Pi.mulSingle_eq_of_ne hk]

private theorem crossRatio_eq_of_diagonal_right (e : ℕ) (he : (e : F) ≠ 0)
    (hA : ∀ a : A, a ^ e = 1) {i j : Fin B.length} (hij : i ≠ j) (g : GeneralLinear (B.size i) F)
    (hdiag : ∀ t : Fin (B.size j) → Fˣ,
      ambientBlockCocycleRatio B σ i j g (diagonalUnits t) =
        H (determinant g) (determinant (diagonalUnits t)) ^ (2 * c + 1))
    (h : GeneralLinear (B.size j) F) :
    ambientBlockCocycleRatio B σ i j g h = H (determinant g) (determinant h) ^ (2 * c + 1) := by
  let f := (ambientBlock B j).codRestrict (Subgroup.centralizer {ambientBlock B i g})
    (fun w => Subgroup.mem_centralizer_singleton_iff.mpr (ambientBlock_commute B hij g w).symm.eq)
  let χ := (σ.centralizerCommutatorCharacter (ambientBlock B i g)).comp f
  let ψ := ((H (determinant g)).comp (determinant : GeneralLinear (B.size j) F →* Fˣ)) ^ (2 * c + 1)
  have hχ (w : GeneralLinear (B.size j) F) : (χ / ψ) w =
      ambientBlockCocycleRatio B σ i j g w / H (determinant g) (determinant w) ^ (2 * c + 1) := rfl
  have hz := character_eq_one_of_diagonal (χ / ψ) e he hA
    (fun t => (hχ _).trans (div_eq_one.mpr (hdiag t))) h
  rw [hχ] at hz
  exact div_eq_one.mp hz

/-- The ambient cocycle commutator ratio for distinct blocks is determined by their determinants. -/
theorem ambientCrossBlockRatio
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (e : ℕ) (he : (e : F) ≠ 0)
    (hA : ∀ a : A, a ^ e = 1) {i j : Fin B.length} (hij : i ≠ j)
    (g : GeneralLinear (B.size i) F) (h : GeneralLinear (B.size j) F) :
    ambientBlockCocycleRatio B σ i j g h = H (determinant g) (determinant h) ^ (2 * c + 1) := by
  have hd (t : Fin (B.size i) → Fˣ) :
      ambientBlockCocycleRatio B σ i j (diagonalUnits t) h =
        H (determinant (diagonalUnits t)) (determinant h) ^ (2 * c + 1) :=
    crossRatio_eq_of_diagonal_right B σ H c e he hA hij (diagonalUnits t)
      (crossRatio_diagonals B σ H c hσ hskew hij t) h
  have swapRatio (t : GeneralLinear (B.size i) F) :
      ambientBlockCocycleRatio B σ j i h t = (ambientBlockCocycleRatio B σ i j t h)⁻¹ := by
    simp only [ambientBlockCocycleRatio, inv_div]
  have hr := crossRatio_eq_of_diagonal_right B σ H c e he hA hij.symm h (fun t => by
    rw [swapRatio, hd, hskew, inv_zpow, inv_inv]) g
  rw [swapRatio, hskew, inv_zpow] at hr
  exact inv_injective hr

/-- The same formula computes commutators of arbitrary lifts of the two blocks. -/
theorem ambientCrossBlockCommutator
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (e : ℕ) (he : (e : F) ≠ 0)
    (hA : ∀ a : A, a ^ e = 1) {i j : Fin B.length} (hij : i ≠ j)
    (g : GeneralLinear (B.size i) F) (h : GeneralLinear (B.size j) F)
    (x y : σ.Extension) (hx : x.right = ambientBlock B i g) (hy : y.right = ambientBlock B j h) :
    ⁅x, y⁆ = inl σ (H (determinant g) (determinant h) ^ (2 * c + 1)) := by
  have hxy : Commute x.right y.right := by
    rw [hx, hy]
    exact ambientBlock_commute B hij g h
  rw [CentralTwoCocycle.commutator_of_commute σ x y hxy, hx, hy]
  exact congrArg (inl σ) (ambientCrossBlockRatio B σ H c hσ hskew e he hA hij g h)

/-- Whether two block lifts commute depends only on the indicated Hilbert-symbol power. -/
theorem ambientCrossBlockCommute_iff
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (e : ℕ) (he : (e : F) ≠ 0)
    (hA : ∀ a : A, a ^ e = 1) {i j : Fin B.length} (hij : i ≠ j)
    (g : GeneralLinear (B.size i) F) (h : GeneralLinear (B.size j) F)
    (x y : σ.Extension) (hx : x.right = ambientBlock B i g) (hy : y.right = ambientBlock B j h) :
    Commute x y ↔ H (determinant g) (determinant h) ^ (2 * c + 1) = 1 := by
  change x * y = y * x ↔ _
  rw [← commutatorElement_eq_one_iff_mul_comm,
    ambientCrossBlockCommutator B σ H c hσ hskew e he hA hij g h x y hx hy]
  exact (map_eq_one_iff (inl σ) (NormalizedTwoCocycle.Extension.inl_injective σ))

end Langlands.KazhdanPatterson
