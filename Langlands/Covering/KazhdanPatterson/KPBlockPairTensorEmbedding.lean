import Langlands.Covering.KazhdanPatterson.KPBlockPairPowerTensor
import Langlands.Covering.KazhdanPatterson.KPTensorRealizations
import Langlands.Covering.KazhdanPatterson.KPWeakEquivalence
import Langlands.Representation.Clifford.FiniteIndexTwist

/-!
# A two-block metaplectic tensor embedded in a uniform metaplectic tensor

First, twisting a metaplectic tensor product by a character of the covered Levi that is trivial on
its determinant-power subgroup gives a metaplectic tensor product of the same block
representations, with the central character multiplied by the character.

Second, let `τ` be a metaplectic tensor product of irreducible genuine representations `π i` on
the covered Levi of the uniform shape `(r, …, r)`, and let `ι` map the covered Levi of the
two-block shape `(r, r)` into it, matching the two block inclusions with those of blocks `a ≠ b`
on determinant-power preimages. For the Kazhdan–Patterson torus law and a pairing whose radical
is the subgroup of `n`-th powers, there is a metaplectic tensor product `Y` of `(π a, π b)` with an
injective linear map `Y → τ` intertwining the action of `g` on `Y` with that of `ι g` on `τ`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

section LeviTwist

universe uF uA uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)

/-- Twist a genuine representation of the covered Levi by a character trivial on its
determinant-power subgroup. -/
def coveredLeviPowerTwist (χ : leviPreimage B σ →* ℂˣ)
    (hχ : ∀ x ∈ coveredLeviPowerSubgroup B e σ, χ x = 1) :
    letI : TopologicalSpace σ.Extension := D.topology
    GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε ⥤
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε :=
  letI : TopologicalSpace σ.Extension := D.topology
  GenuineSmoothRep.twistFunctor _ ε χ
    (Subgroup.isOpen_mono (fun x hx => hχ x hx) (coveredLeviPowerOpenSubgroup B e σ he D).isOpen)
    (fun a => hχ _ (leviPreimageCoefficientInclusion_mem_coveredLeviPowerSubgroup B e σ a))

variable (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{uA, max uF uA, uV} (inl (twistedBlockCocycle B κ H c i)) ε)

set_option maxHeartbeats 1000000 in
/-- A twist by a character of the covered Levi trivial on its determinant-power subgroup carries
a metaplectic tensor product to one of the same block representations, with the central
character multiplied by the character. -/
theorem IsGenuineMetaplecticTensorProduct.leviPowerTwist
    (ω ω' : Subgroup.center σ.Extension →* ℂˣ)
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε)
    (χ : leviPreimage B σ →* ℂˣ) (hχ : ∀ x ∈ coveredLeviPowerSubgroup B e σ, χ x = 1)
    (hω : ∀ z : Subgroup.center σ.Extension,
      χ ⟨(z : σ.Extension), center_le_leviPreimage B σ z.property⟩ * ω z = ω' z)
    (hτ : IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω τ) :
    IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω'
      ((coveredLeviPowerTwist B e σ he D ε χ hχ).obj τ) := by
  let : TopologicalSpace σ.Extension := D.topology
  have hopen : IsOpen (χ.ker : Set (leviPreimage B σ)) :=
    Subgroup.isOpen_mono (fun x hx => hχ x hx) (coveredLeviPowerOpenSubgroup B e σ he D).isOpen
  obtain ⟨hirr, hcenter, f, v, hv⟩ := hτ
  refine ⟨?_, ?_, ?_⟩
  · exact (SmoothRep.isIrreducible_twist_iff χ hopen τ.obj).mpr hirr
  · intro z w
    let w₀ : τ.obj := w
    change ((χ ⟨(z : σ.Extension), center_le_leviPreimage B σ z.property⟩ : ℂˣ) : ℂ) •
      τ.obj.representation ⟨z.val, center_le_leviPreimage B σ z.property⟩ w₀ = (ω' z : ℂ) • w₀
    rw [hcenter z w₀, smul_smul, ← Units.val_mul, hω z]
  · let T := (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj
    let X := (coveredLeviPowerTwist B e σ he D ε χ hχ).obj τ
    let R := coveredLeviPowerRestriction B e σ D ε
    let g : T.representation.IntertwiningMap (R.obj X).obj.representation :=
      { toLinearMap := (SmoothRep.hom f).toLinearMap
        isIntertwining' := fun x => by
          have h1 := hχ x.val x.property
          ext w
          change SmoothRep.hom f (T.representation x w) =
            ((χ x.val : ℂˣ) : ℂ) • τ.obj.representation x.val (SmoothRep.hom f w)
          rw [h1, Units.val_one, one_smul]
          exact (SmoothRep.hom f).isIntertwining _ _ x w }
    exact ⟨SmoothRep.ofHom g, v, hv⟩

end LeviTwist

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

private theorem fin_ofPair_cases' {r s : ℕ} (hr : 0 < r) (hs : r + r = s)
    (i : Fin (BlockShape.ofPair r r hr hr hs).length) :
    i = ⟨0, Nat.zero_lt_two⟩ ∨ i = ⟨1, Nat.one_lt_two⟩ := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl
  | ⟨k + 2, hk⟩ => exact absurd hk (by change ¬ (k + 2 < 2); omega)

set_option maxHeartbeats 8000000 in
/-- Under the torus law for the covers and a pairing whose radical consists of `n`-th powers, a
uniform metaplectic tensor `τ` of irreducible factors receives, along `ι`, an injective map from
some metaplectic tensor product `Y` of the factors of two distinct blocks `a, b` on the covered
Levi of the shape `(r, r)`. -/
theorem exists_blockPairTensor_embedding [NeZero n]
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (G k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {t r s : ℕ} (hr : 0 < r) (ht : 0 < (BlockShape.uniform t r hr).length) (hs : r + r = s)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform t r hr)
        (fun i => K ((BlockShape.uniform t r hr).size i)) H c) (G (t * r))
      (MonoidHom.id _) ((BlockShape.uniform t r hr).leviEmbedding F))
    (m₂ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair r r hr hr hs)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c) (G s)
      (MonoidHom.id _) ((BlockShape.ofPair r r hr hr hs).leviEmbedding F))
    (π : ∀ i : Fin (BlockShape.uniform t r hr).length,
      KPGenuineSmoothRep.{u, u} (G ((BlockShape.uniform t r hr).size i))
        (D ((BlockShape.uniform t r hr).size i)).topology ε)
    (ω : Subgroup.center (G (t * r)).Extension →* ℂˣ)
    (τ : letI := (D (t * r)).topology
      GenuineSmoothRep.{u, u, u}
        (leviPreimageCoefficientInclusion (BlockShape.uniform t r hr) (G (t * r))) ε)
    (hτ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform t r hr) n (G (t * r)) hn
      (D (t * r)) ε (fun i => K ((BlockShape.uniform t r hr).size i)) H c m hA
      (fun i => D ((BlockShape.uniform t r hr).size i)) ht π ω τ)
    (a b : Fin (BlockShape.uniform t r hr).length) (hab : a ≠ b)
    (hπa : letI := (D ((BlockShape.uniform t r hr).size a)).topology; (π a).obj.IsIrreducible)
    (hπb : letI := (D ((BlockShape.uniform t r hr).size b)).topology; (π b).obj.IsIrreducible)
    (ι : leviPreimage (BlockShape.ofPair r r hr hr hs) (G s) →*
      leviPreimage (BlockShape.uniform t r hr) (G (t * r)))
    (hι₀ : ∀ x : (G r).Extension, x ∈ determinantPowerPreimage (G r) n →
      ((ι (coveredLeviBlockInclusion (BlockShape.ofPair r r hr hr hs) (G s)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ (0 : Fin 2) x)) :
          (G (t * r)).Extension) =
        coveredLeviBlockInclusion (BlockShape.uniform t r hr) (G (t * r))
          (fun i => K ((BlockShape.uniform t r hr).size i)) H c m a x)
    (hι₁ : ∀ x : (G r).Extension, x ∈ determinantPowerPreimage (G r) n →
      ((ι (coveredLeviBlockInclusion (BlockShape.ofPair r r hr hr hs) (G s)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ (1 : Fin 2) x)) :
          (G (t * r)).Extension) =
        coveredLeviBlockInclusion (BlockShape.uniform t r hr) (G (t * r))
          (fun i => K ((BlockShape.uniform t r hr).size i)) H c m b x) :
    letI := (D (t * r)).topology
    letI := (D s).topology
    ∃ (ω₂ : Subgroup.center (G s).Extension →* ℂˣ)
      (Y : GenuineSmoothRep.{u, u, u}
        (leviPreimageCoefficientInclusion (BlockShape.ofPair r r hr hr hs) (G s)) ε),
      IsGenuineMetaplecticTensorProduct (BlockShape.ofPair r r hr hr hs) n (G s) hn (D s) ε
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ hA
        (fun i => D ((BlockShape.ofPair r r hr hr hs).size i)) Nat.zero_lt_two
        (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (G k) (D k).topology ε)
          hr hr hs (π a) (π b)) ω₂ Y ∧
      ∃ h : Y.obj →ₗ[ℂ] τ.obj, Function.Injective h ∧
        ∀ (g : leviPreimage (BlockShape.ofPair r r hr hr hs) (G s)) (v : Y.obj),
          h (Y.obj.representation g v) = τ.obj.representation (ι g) (h v) := by
  classical
  let : TopologicalSpace (G (t * r)).Extension := (D (t * r)).topology
  let : TopologicalSpace (G s).Extension := (D s).topology
  let : TopologicalSpace (G r).Extension := (D r).topology
  let : ∀ i : Fin (BlockShape.ofPair r r hr hr hs).length,
      TopologicalSpace (G ((BlockShape.ofPair r r hr hr hs).size i)).Extension :=
    fun i => (D ((BlockShape.ofPair r r hr hr hs).size i)).topology
  let B₂ := BlockShape.ofPair r r hr hr hs
  let κ₂ := fun i : Fin B₂.length => K (B₂.size i)
  let Dᵢ₂ := fun i : Fin B₂.length => D (B₂.size i)
  let fam := blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (G k) (D k).topology ε)
    hr hr hs (π a) (π b)
  have hfam : ∀ i, (fam i).obj.IsIrreducible := by
    intro i
    rcases fin_ofPair_cases' hr hs i with rfl | rfl
    · exact hπa
    · exact hπb
  -- a two-block tensor product of the pair
  obtain ⟨ω₀, Y₀, hY₀⟩ := exists_isGenuineMetaplecticTensorProduct_some_centralCharacter B₂ n
    (G s) hn (D s) ε κ₂ H c m₂ hA Dᵢ₂ Nat.zero_lt_two fam hfam (by omega) hskew hrad
    (hdiag s) (fun i => hdiag (B₂.size i))
  have hY₀' := hY₀
  obtain ⟨hY₀irr, -, f₀, x₀, hx₀⟩ := hY₀'
  -- the pair power tensor inside the uniform tensor
  obtain ⟨P, hP⟩ := exists_blockPairPowerTensor_intertwining hn hA K H c D ε hr ht hs m m₂ π ω τ
    hτ a b hab ι hι₀ hι₁
  -- transfer to the restriction of `Y₀`
  have : (blockCoverPowerSubgroup B₂ n κ₂ H c).FiniteIndex :=
    blockCoverPowerSubgroup_finiteIndex B₂ n κ₂ H c hn
  have : (coveredLeviPowerSubgroup B₂ n (G s)).FiniteIndex :=
    coveredLeviPowerSubgroup_finiteIndex B₂ n (G s) hn
  have hf₀ : SmoothRep.hom f₀ ≠ 0 := fun h0 => hx₀ (by rw [h0]; rfl)
  obtain ⟨Q, hQ⟩ := Clifford.exists_intertwining_comp_subtype (coveredLeviPowerSubgroup B₂ n (G s))
    (blockCoverPowerSubgroup B₂ n κ₂ H c) _
    (isIrreducible_blockCoverExternal B₂ ε κ₂ H c Dᵢ₂ fam hfam)
    (coveredLeviBlockPowerTensor B₂ n (G s) hn (D s) ε κ₂ H c m₂ hA Dᵢ₂ Nat.zero_lt_two
      fam).obj.representation
    (exists_coveredLeviBlockPowerTensor_eq B₂ n (G s) hn (D s) ε κ₂ H c m₂ hA Dᵢ₂
      Nat.zero_lt_two fam)
    (blockCoverLift B₂ κ₂ H c (G s) m₂)
    (coveredLeviBlockPowerTensor_conj B₂ n (G s) hn (D s) ε κ₂ H c m₂ hA Dᵢ₂ Nat.zero_lt_two fam)
    Y₀.obj.representation hY₀irr (τ.obj.representation.comp ι) (SmoothRep.hom f₀) hf₀ P hP
  -- a character twist carrying `Y₀` into `τ ∘ ι`
  obtain ⟨χ, hχN, tw, htw⟩ := Clifford.exists_twist_intertwining_of_finiteIndex
    (coveredLeviPowerSubgroup B₂ n (G s)) Y₀.obj.representation (τ.obj.representation.comp ι)
    (fun x y => commutatorElement_mem_coveredLeviPowerSubgroup B₂ n (G s) x y) Q hQ
  have hχinv : ∀ x ∈ coveredLeviPowerSubgroup B₂ n (G s), χ⁻¹ x = 1 := by
    intro x hx
    rw [MonoidHom.inv_apply, hχN hx, inv_one]
  let ω₂ : Subgroup.center (G s).Extension →* ℂˣ :=
    (χ⁻¹.comp (Subgroup.inclusion (center_le_leviPreimage B₂ (G s)))) * ω₀
  let Y := (coveredLeviPowerTwist B₂ n (G s) hn (D s) ε χ⁻¹ hχinv).obj Y₀
  have hY : IsGenuineMetaplecticTensorProduct B₂ n (G s) hn (D s) ε κ₂ H c m₂ hA Dᵢ₂
      Nat.zero_lt_two fam ω₂ Y :=
    IsGenuineMetaplecticTensorProduct.leviPowerTwist B₂ n (G s) hn (D s) ε κ₂ H c m₂ hA
      Dᵢ₂ Nat.zero_lt_two fam ω₀ ω₂ Y₀ χ⁻¹ hχinv (fun _ => rfl) hY₀
  refine ⟨ω₂, Y, hY, tw.toLinearMap, ?_, ?_⟩
  · have hYirr : Y.obj.representation.IsIrreducible := hY.1
    let tw' : Representation.IntertwiningMap Y.obj.representation (τ.obj.representation.comp ι) :=
      tw.toLinearMap.intertwiningMap_of_isIntertwiningMap (ρ := Y.obj.representation)
        (σ := τ.obj.representation.comp ι) fun g v => by
        change tw (((χ⁻¹ g : ℂˣ) : ℂ) • Y₀.obj.representation g v) =
          τ.obj.representation (ι g) (tw v)
        rw [map_smul]
        have h1 := tw.isIntertwining _ _ g v
        change tw (Y₀.obj.representation g v) =
          ((χ g : ℂˣ) : ℂ) • τ.obj.representation (ι g) (tw v) at h1
        rw [h1, smul_smul, ← Units.val_mul, MonoidHom.inv_apply, inv_mul_cancel, Units.val_one,
          one_smul]
    rcases Representation.IsIrreducible.injective_or_eq_zero tw' with hinj | h0
    · exact hinj
    · exfalso
      apply htw
      ext v
      exact LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap h0) v
  · intro g v
    change tw (((χ⁻¹ g : ℂˣ) : ℂ) • Y₀.obj.representation g v) = τ.obj.representation (ι g) (tw v)
    rw [map_smul]
    have h1 := tw.isIntertwining _ _ g v
    change tw (Y₀.obj.representation g v) = ((χ g : ℂˣ) : ℂ) • τ.obj.representation (ι g) (tw v)
      at h1
    rw [h1, smul_smul, ← Units.val_mul, MonoidHom.inv_apply, inv_mul_cancel, Units.val_one,
      one_smul]

end Langlands.KazhdanPatterson
