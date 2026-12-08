import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.KPLocalUnipotentLifts
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Group.GL.TwoBlockShape
import Langlands.GroupTheory.NilpotentPowerSection

/-! # Local two-block radicals inside the adelic lifted radicals

The lifted unipotent radical of the two-block parabolic of shape `(m, b)` in a local cover of
`GL_{r+1}` at a finite place `v` is carried, by the inclusion of the local cover into the adelic
cover, into the lifted adelic radical of the same shape: its elements go to lifts of adelic block
matrices supported at `v`.
-/

noncomputable section

namespace Langlands.ProductLeviChamber

open GeneralLinear

variable {R : Type*} [CommRing R] {N m b : ℕ} (hm : 0 < m) (hmN : m < N) (hmb : m + b = N)

private theorem twoBlock_index_left (x : Fin m) :
    (twoBlock N m hm hmN).index ⟨0, by change 0 < 2; omega⟩ ⟨x.val, by change x.val < m; exact x.isLt⟩ =
      (finSumFinEquiv.trans (finCongr hmb)) (Sum.inl x) := by
  apply Fin.ext
  rw [twoBlock_index_val]
  simp

private theorem twoBlock_index_right (y : Fin b) :
    (twoBlock N m hm hmN).index ⟨1, by change 1 < 2; omega⟩ ⟨y.val, by change y.val < N - m; omega⟩ =
      (finSumFinEquiv.trans (finCongr hmb)) (Sum.inr y) := by
  apply Fin.ext
  rw [twoBlock_index_val]
  simp

private theorem twoBlock_index_cases (i : Fin (twoBlock N m hm hmN).length)
    (x : Fin ((twoBlock N m hm hmN).size i)) :
    (i.val = 0 ∧ ∃ x' : Fin m, (twoBlock N m hm hmN).index i x =
        (finSumFinEquiv.trans (finCongr hmb)) (Sum.inl x')) ∨
      (i.val = 1 ∧ ∃ y' : Fin b, (twoBlock N m hm hmN).index i x =
        (finSumFinEquiv.trans (finCongr hmb)) (Sum.inr y')) := by
  obtain ⟨i, hi⟩ := i
  have hi2 : i < 2 := hi
  have hx := x.isLt
  interval_cases i
  · change x.val < m at hx
    refine Or.inl ⟨rfl, ⟨x.val, hx⟩, Fin.ext ?_⟩
    rw [twoBlock_index_val]
    simp
  · change x.val < N - m at hx
    refine Or.inr ⟨rfl, ⟨x.val, by omega⟩, Fin.ext ?_⟩
    rw [twoBlock_index_val]
    simp

/-- A block upper unipotent matrix of shape `(m, b)` lies in the unipotent radical of the
two-block parabolic of shape `(m, N - m)`. -/
theorem blockUnipotent_mem_unipotentSubgroup_twoBlock (C : Matrix (Fin m) (Fin b) R) :
    blockUnipotent hmb C ∈ (twoBlock N m hm hmN).unipotentSubgroup R := by
  rw [BlockShape.mem_unipotentSubgroup_iff, BlockShape.mem_parabolic_iff]
  constructor
  · intro i j x y hji
    have hji' : j.val < i.val := hji
    rcases twoBlock_index_cases hm hmN hmb i x with ⟨hi, x', hx⟩ | ⟨hi, x', hx⟩
    · omega
    · rcases twoBlock_index_cases hm hmN hmb j y with ⟨hj, y', hy⟩ | ⟨hj, y', hy⟩
      · rw [hx, hy, blockUnipotent_val]
        simp [Matrix.reindex_apply]
      · omega
  · intro i x y
    have hxy : x = y ↔ (twoBlock N m hm hmN).index i x = (twoBlock N m hm hmN).index i y :=
      ((twoBlock N m hm hmN).index i).injective.eq_iff.symm
    rcases twoBlock_index_cases hm hmN hmb i x with ⟨hi, x', hx⟩ | ⟨hi, x', hx⟩ <;>
      rcases twoBlock_index_cases hm hmN hmb i y with ⟨hi', y', hy⟩ | ⟨hi', y', hy⟩
    · simp only [hxy]
      rw [hx, hy, blockUnipotent_val]
      simp [Matrix.reindex_apply, Matrix.one_apply]
    · omega
    · omega
    · simp only [hxy]
      rw [hx, hy, blockUnipotent_val]
      simp [Matrix.reindex_apply, Matrix.one_apply]

/-- Every element of the unipotent radical of the two-block parabolic of shape `(m, N - m)` is a
block upper unipotent matrix. -/
theorem exists_blockUnipotent_eq_of_mem_unipotentSubgroup_twoBlock {g : GeneralLinear N R}
    (hg : g ∈ (twoBlock N m hm hmN).unipotentSubgroup R) :
    ∃ C : Matrix (Fin m) (Fin b) R, blockUnipotent hmb C = g := by
  obtain ⟨hP, hd⟩ := ((twoBlock N m hm hmN).mem_unipotentSubgroup_iff R g).mp hg
  rw [BlockShape.mem_parabolic_iff] at hP
  let e := finSumFinEquiv.trans (finCongr hmb)
  refine ⟨Matrix.of fun x y => g.val (e (Sum.inl x)) (e (Sum.inr y)), Units.ext ?_⟩
  ext p q
  obtain ⟨p, rfl⟩ := e.surjective p
  obtain ⟨q, rfl⟩ := e.surjective q
  rw [blockUnipotent_val, Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply,
    e.symm_apply_apply]
  rcases p with x | y <;> rcases q with x' | y'
  · rw [Matrix.fromBlocks_apply₁₁, ← twoBlock_index_left hm hmN hmb x,
      ← twoBlock_index_left hm hmN hmb x', hd, Matrix.one_apply]
    simp [Fin.ext_iff]
  · rfl
  · rw [Matrix.fromBlocks_apply₂₁, ← twoBlock_index_left hm hmN hmb x',
      ← twoBlock_index_right hm hmN hmb y, hP _ _ _ _ (show (0 : ℕ) < 1 by omega)]
    rfl
  · rw [Matrix.fromBlocks_apply₂₂, ← twoBlock_index_right hm hmN hmb y,
      ← twoBlock_index_right hm hmN hmb y', hd, Matrix.one_apply]
    simp [Fin.ext_iff]

end Langlands.ProductLeviChamber

open private blockUpperUnipotentHom from Langlands.Covering.KazhdanPatterson.KPLocalUnipotentLifts

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open IsDedekindDomain NumberField
open Classical

attribute [local instance] trivialCoefficientAction

universe u w

/-- Two homomorphisms from the additive group of `a × b` matrices over a field in which `n` is
invertible are equal when their compositions with a homomorphism `q` agree, provided the kernel
of `q` is central and killed by `n`. -/
theorem matrix_monoidHom_ext_of_map_eq {F : Type*} [Field F] {a b n : ℕ} (hn : (n : F) ≠ 0)
    {E G : Type*} [Group E] [Group G] (q : E →* G) (hc : q.ker ≤ Subgroup.center E)
    (hk : ∀ z ∈ q.ker, z ^ n = 1) {α β : Multiplicative (Matrix (Fin a) (Fin b) F) →* E}
    (h : ∀ C, q (α C) = q (β C)) : α = β := by
  refine MonoidHom.ext fun C => ?_
  have hC : (Multiplicative.ofAdd ((n : F)⁻¹ • C.toAdd)) ^ n = C := by
    change n • ((n : F)⁻¹ • C.toAdd) = C.toAdd
    rw [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ hn, one_smul]
  rw [← hC, map_pow, map_pow]
  exact pow_eq_of_map_eq_of_central_kernel n q hc hk (h _)

section Adelic

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (hA : ∀ a : A, a ^ n = 1)

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K

include hA in
/-- A homomorphism `t` from the block matrices of shape `(a, b)` over the completion at `v` into the
local cover at `v`, lying over the block upper unipotent matrices, is carried by the inclusion of
the local cover into every lift `L` of the adelic block radical: `t C` goes to the lift of the adele
matrix supported at `v` with component `C`. -/
theorem localEmbedding_eq_of_projection_eq_blockUnipotent (v : V) {a b : ℕ} (hab : a + b = r)
    {L : AdelicBlockUnipotent K a b →* D.cocycle.Extension}
    (hL : IsUnipotentLift (kpNumberFieldAdelicProjection D) hab L)
    (t : Multiplicative (Matrix (Fin a) (Fin b) (F v)) →* (D.localCocycle v).Extension)
    (ht : ∀ C, projection (D.localCocycle v) (t C) = blockUnipotent hab C.toAdd)
    (C : Matrix (Fin a) (Fin b) (F v)) :
    D.localEmbedding v (t (Multiplicative.ofAdd C)) =
      L (Multiplicative.ofAdd (C.map (kpAdeleSingle v))) := by
  have : CharZero (F v) := charZero_of_injective_algebraMap (algebraMap K (F v)).injective
  have hn : ((n : ℕ) : F v) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hteq : t = (kpLocalUpperUnipotentLift D hA v).comp (blockUpperUnipotentHom hab) :=
    matrix_monoidHom_ext_of_map_eq hn (projection (D.localCocycle v))
      (D.localCocycle v).ker_projection_le_center ((D.localCocycle v).ker_projection_pow n hA)
      (fun X => by
        rw [ht, MonoidHom.comp_apply, projection_kpLocalUpperUnipotentLift]
        rfl)
  rw [hteq]
  exact localEmbedding_kpLocalUpperUnipotentLift_blockUnipotent D hA v hab hL C

end Adelic

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0) {m b : ℕ} (hm : 0 < m) (hmr : m < r + 1) (hmb : m + b = r + 1)

/-- The block upper unipotent matrices of shape `(m, b)`, `m + b = r + 1`, lifted to the local
cover by the canonical section `kpRadicalSection` over the radical of the two-block parabolic. -/
def kpTwoBlockRadicalLift : Multiplicative (Matrix (Fin m) (Fin b) F) →* σ.Extension :=
  (kpRadicalSection σ hn (ProductLeviChamber.twoBlock (r + 1) m hm hmr)).comp
    { toFun := fun X => ⟨blockUnipotent hmb X.toAdd,
        ProductLeviChamber.blockUnipotent_mem_unipotentSubgroup_twoBlock hm hmr hmb X.toAdd⟩
      map_one' := Subtype.ext (blockUnipotent_zero hmb)
      map_mul' := fun X Y => Subtype.ext (blockUnipotent_add hmb X.toAdd Y.toAdd) }

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_kpTwoBlockRadicalLift (C : Multiplicative (Matrix (Fin m) (Fin b) F)) :
    projection σ (kpTwoBlockRadicalLift σ hn hm hmr hmb C) = blockUnipotent hmb C.toAdd :=
  projection_kpRadicalSection σ hn _ _

/-- Every element of the lifted radical of the two-block parabolic of shape `(m, r + 1 - m)` is
`kpTwoBlockRadicalLift` of a block matrix. -/
theorem exists_kpTwoBlockRadicalLift_eq (D : LocalSplitData (projection σ)) {x : σ.Extension}
    (hx : x ∈ @ClosedSemidirect.Triple.U σ.Extension _ D.topology
      (kpParabolicTriple σ D hn (ProductLeviChamber.twoBlock (r + 1) m hm hmr))) :
    ∃ C, kpTwoBlockRadicalLift σ hn hm hmr hmb (Multiplicative.ofAdd C) = x := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨C, hC⟩ :=
    ProductLeviChamber.exists_blockUnipotent_eq_of_mem_unipotentSubgroup_twoBlock hm hmr hmb
      u.property
  exact ⟨C, congrArg (kpRadicalSection σ hn _) (Subtype.ext hC)⟩

end Local

section FinitePlace

open GlobalClassFieldTheory.Reciprocity

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (KTheory.placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (KTheory.placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (KTheory.placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K,
    J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hn : ((n : ℕ) : (HeightOneSpectrum.adicAbv K v).Completion) ≠ 0)
  {m b : ℕ} (hm : 0 < m) (hmr : m < r + 1) (hmb : m + b = r + 1)

/-- The inclusion of the local cover at the finite place `v` into the adelic cover carries the
lift of a block matrix `C` of shape `(m, b)` to `L` of the adele matrix supported at `v` with
component `C`, for every lift `L` of the adelic block radical of shape `(m, b)`. -/
theorem kpFinitePlaceAdelicEmbedding_kpTwoBlockRadicalLift
    {L : AdelicBlockUnipotent K m b →*
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension}
    (hL : IsUnipotentLift (kpNumberFieldAdelicProjection
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)) hmb L)
    (C : Matrix (Fin m) (Fin b) (HeightOneSpectrum.adicAbv K v).Completion) :
    WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs
        (kpTwoBlockRadicalLift (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) hn hm hmr
          hmb (Multiplicative.ofAdd C)) =
      L (Multiplicative.ofAdd (C.map (kpAdeleSingle (.inl v)))) := by
  let e := WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a => Subtype.ext a.property
  refine localEmbedding_eq_of_projection_eq_blockUnipotent _ hA (.inl v) hmb hL
    (e.symm.toMonoidHom.comp
      (kpTwoBlockRadicalLift (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) hn hm hmr
        hmb)) (fun X => ?_) C
  have h1 := WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right hζ v c hc ρ hJ s hs
    (e.symm (kpTwoBlockRadicalLift (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) hn hm
      hmr hmb X))
  rw [MulEquiv.apply_symm_apply] at h1
  exact h1.symm.trans (projection_kpTwoBlockRadicalLift _ hn hm hmr hmb X)

/-- The inclusion of the local cover at the finite place `v` into the adelic cover carries the
lifted radical of the two-block parabolic of shape `(m, r + 1 - m)` into the image of every lift
`L` of the adelic block radical of shape `(m, b)`. -/
theorem exists_kpFinitePlaceAdelicEmbedding_eq_of_mem_kpParabolicTriple_U
    (Dv : LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)))
    {L : AdelicBlockUnipotent K m b →*
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension}
    (hL : IsUnipotentLift (kpNumberFieldAdelicProjection
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)) hmb L)
    {x : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension}
    (hx : x ∈ @ClosedSemidirect.Triple.U _ _ Dv.topology
      (kpParabolicTriple _ Dv hn (ProductLeviChamber.twoBlock (r + 1) m hm hmr))) :
    ∃ Y, WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs x =
      L (Multiplicative.ofAdd Y) := by
  obtain ⟨C, rfl⟩ := exists_kpTwoBlockRadicalLift_eq _ hn hm hmr hmb Dv hx
  exact ⟨_, kpFinitePlaceAdelicEmbedding_kpTwoBlockRadicalLift hζ v c hc ρ hJ s hs hn hm hmr hmb hL C⟩

end FinitePlace

end Langlands.KazhdanPatterson
