import Langlands.Covering.KazhdanPatterson.CoveredLeviCentralExtension

/-! # Conjugation of the determinant-power blocks by the separate block covers

Elements of the separate twisted block covers are assembled into the covered standard Levi by
multiplying their coefficients. This assembly is not multiplicative in general, but conjugating an
assembled tuple of determinant-power blocks by an assembled tuple of arbitrary blocks agrees with
assembling the blockwise conjugate.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe uF uA

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)

/-- The product of the projections of the separate block covers to the standard Levi. -/
def blockCoverProjection : (∀ i, (twistedBlockCocycle B κ H c i).Extension) →* B.Levi F :=
  MonoidHom.pi fun i => (projection (twistedBlockCocycle B κ H c i)).comp (Pi.evalMonoidHom _ i)

/-- The tuples of block-cover elements whose blocks have determinants that are `e`-th powers. -/
def blockCoverPowerSubgroup : Subgroup (∀ i, (twistedBlockCocycle B κ H c i).Extension) :=
  (blockPowerQuotientMap (F := F) B e).ker.comap (blockCoverProjection B κ H c)

instance : (blockCoverPowerSubgroup B e κ H c).Normal :=
  inferInstanceAs (((blockPowerQuotientMap (F := F) B e).ker.comap
    (blockCoverProjection B κ H c)).Normal)

theorem mem_blockCoverPowerSubgroup_iff (x : ∀ i, (twistedBlockCocycle B κ H c i).Extension) :
    x ∈ blockCoverPowerSubgroup B e κ H c ↔ ∀ i, x i ∈ powerFactorPreimage B e κ H c i := by
  change blockCoverProjection B κ H c x ∈ (blockPowerQuotientMap (F := F) B e).ker ↔ _
  rw [mem_blockPowerQuotientMap_ker_iff]
  rfl

/-- Assemble elements of the separate block covers into the covered standard Levi, multiplying
their coefficients. -/
def blockAssembly (w : ∀ i, (twistedBlockCocycle B κ H c i).Extension) :
    (blockLeviCocycle B κ H c).Extension :=
  ⟨∏ i, (w i).left, fun i => (w i).right⟩

/-- Conjugation of an assembled tuple of determinant-power blocks by an assembled tuple of
blocks is the assembly of the blockwise conjugate. -/
theorem blockAssembly_mul_eq (hexp : ∀ a : A, a ^ e = 1)
    (w x : ∀ i, (twistedBlockCocycle B κ H c i).Extension)
    (hx : x ∈ blockCoverPowerSubgroup B e κ H c) :
    blockAssembly B κ H c w * blockAssembly B κ H c x =
      blockAssembly B κ H c (w * x * w⁻¹) * blockAssembly B κ H c w := by
  have hx' : ∀ i, ∃ a : Fˣ, a ^ e = determinant (x i).right :=
    (mem_blockCoverPowerSubgroup_iff B e κ H c x).mp hx
  choose t ht using hx'
  set u := w * x * w⁻¹ with hu_def
  have hu : ∀ i, determinant (u i).right = determinant (x i).right := by
    intro i
    change determinant ((w i).right * (x i).right * (w i).right⁻¹) = _
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  have hpow : ∀ (a : Fˣ) (b : Fˣ), H (a ^ e) b = 1 := fun a b => by
    rw [map_pow, MonoidHom.pow_apply, hexp]
  have hpow' : ∀ (a : Fˣ) (b : Fˣ), H b (a ^ e) = 1 := fun a b => by
    rw [map_pow, hexp]
  have hblock : ∀ i, (u i).left * (w i).left * κ i ((u i).right, (w i).right) =
      (w i).left * (x i).left * κ i ((w i).right, (x i).right) := by
    intro i
    have h := congrArg NormalizedTwoCocycle.Extension.left
      (show u i * w i = w i * x i by
        change w i * x i * (w i)⁻¹ * w i = w i * x i
        group)
    change (u i).left * (w i).left * (κ i ((u i).right, (w i).right) *
        H (determinant (u i).right) (determinant (w i).right) ^ c) =
      (w i).left * (x i).left * (κ i ((w i).right, (x i).right) *
        H (determinant (w i).right) (determinant (x i).right) ^ c) at h
    rw [hu i, ← ht i, hpow, hpow', one_zpow, mul_one, mul_one] at h
    exact h
  have hdx : blockDeterminants B (fun i => (x i).right) = t ^ e :=
    funext fun i => (ht i).symm
  have hdu : blockDeterminants B (fun i => (u i).right) = t ^ e :=
    funext fun i => ((hu i).trans (ht i).symm)
  apply NormalizedTwoCocycle.Extension.ext
  · change (∏ i, (w i).left) * (∏ i, (x i).left) *
        blockLeviCocycle B κ H c ((fun i => (w i).right), (fun i => (x i).right)) =
      (∏ i, (u i).left) * (∏ i, (w i).left) *
        blockLeviCocycle B κ H c ((fun i => (u i).right), (fun i => (w i).right))
    rw [blockLeviCocycle_apply, blockLeviCocycle_apply, blockInternalCocycle_apply,
      blockInternalCocycle_apply, hdx, hdu, map_pow (torusPairing H c _) t e,
      map_pow (torusPairing H c) t e, MonoidHom.pow_apply, hexp, hexp, mul_one, mul_one,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (hblock i).symm
  · funext i
    change (w i).right * (x i).right =
      (w i).right * (x i).right * (w i).right⁻¹ * (w i).right
    group

section Levi

variable (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id A)
    (B.leviEmbedding F))

/-- The element of the covered Levi assembled from a tuple of block-cover elements through the
comparison of the block cocycle with the ambient cocycle. -/
def blockCoverLift (w : ∀ i, (twistedBlockCocycle B κ H c i).Extension) : leviPreimage B σ :=
  ⟨m.toMonoidHom (blockAssembly B κ H c w), ⟨fun i => (w i).right, rfl⟩⟩

/-- Conjugating the lift of a tuple of determinant-power blocks by the lift of a tuple of blocks
gives the lift of the blockwise conjugate. -/
theorem blockCoverLift_conj (hexp : ∀ a : A, a ^ e = 1)
    (w x : ∀ i, (twistedBlockCocycle B κ H c i).Extension)
    (hx : x ∈ blockCoverPowerSubgroup B e κ H c) :
    blockCoverLift B κ H c σ m w * blockCoverLift B κ H c σ m x *
        (blockCoverLift B κ H c σ m w)⁻¹ =
      blockCoverLift B κ H c σ m (w * x * w⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change m.toMonoidHom (blockAssembly B κ H c w) * m.toMonoidHom (blockAssembly B κ H c x) =
    m.toMonoidHom (blockAssembly B κ H c (w * x * w⁻¹)) * m.toMonoidHom (blockAssembly B κ H c w)
  rw [← map_mul, ← map_mul, blockAssembly_mul_eq B e κ H c hexp w x hx]

/-- The tensor quotient map of the determinant-power blocks is the lift of the tuple of blocks. -/
theorem coveredLeviPowerEquiv_projection (hexp : ∀ a : A, a ^ e = 1) (hB : 0 < B.length)
    (y : ∀ i, powerFactorPreimage B e κ H c i) :
    (coveredLeviPowerEquiv B e σ
        ((localAmbientPowerPresentation B e κ H c σ m hexp hB).projection y) :
        leviPreimage B σ) =
      blockCoverLift B κ H c σ m (fun i => (y i : (twistedBlockCocycle B κ H c i).Extension)) :=
  rfl

end Levi

section Local

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The tuples of determinant-power blocks have finite index among all tuples of blocks. -/
theorem blockCoverPowerSubgroup_finiteIndex (he : (e : F) ≠ 0) :
    (blockCoverPowerSubgroup B e κ H c).FiniteIndex := by
  let Q (i : Fin B.length) := GeneralLinear (B.size i) F ⧸ determinantPowerSubgroup e (B.size i) F
  let : ∀ i : Fin B.length, Finite (Q i) := fun i => by
    let : (determinantPowerSubgroup e (B.size i) F).FiniteIndex :=
      determinantPowerSubgroup_finiteIndex e he (B.size i)
    exact Subgroup.finite_quotient_of_finiteIndex
  let q := blockPowerQuotientMap (F := F) B e
  let : Finite q.range := inferInstanceAs (Finite {x : ∀ i, Q i // x ∈ q.range})
  exact inferInstanceAs ((q.ker.comap (blockCoverProjection B κ H c)).FiniteIndex)

end Local

end Langlands.KazhdanPatterson
