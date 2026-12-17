import Langlands.Covering.KazhdanPatterson.KPLeviPowerProduct

/-! # A single multilinear map on adelic blocks and local spherical induction -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (IsUniformizingElement)
open CompletionPadic PadicField.TopologicalData Filter
open Covering.GenuineAutomorphic GeneralLinear
open ProductDetection (powerBlockHom)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}
  {R : Type} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
local notation "P" Y:arg => kpNumberFieldAdelicProjection (KPTraceCoverData.datum Y)

/-- Restrict a block map along compatible homomorphisms on the factors
and the target group. -/
theorem HasEquivariantBlockMap.restrict {I : Type} [Fintype I] {G H E : I → Type}
    [∀ i, Group (G i)] [∀ i, Group (H i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] {M N U V : Type} [Group M] [Group N] [Group U] [Group V]
    {ρ : ∀ i, Representation ℂ (G i) (E i)} {W : ∀ i, Submodule ℂ (E i)}
    {ξ : Representation ℂ M R} {Z : Submodule ℂ R} {α : U →* M} {β : U →* ∀ i, G i}
    (h : HasEquivariantBlockMap ρ W ξ Z α β) (j : N →* M) (f : ∀ i, H i →* G i)
    (α' : V →* N) (β' : V →* ∀ i, H i) (q : V → U)
    (hj : ∀ p, j (α' p) = α (q p)) (hf : ∀ p i, f i (β' p i) = β (q p) i) :
    HasEquivariantBlockMap (fun i => (ρ i).comp (f i)) W (ξ.comp j) Z α' β' := by
  obtain ⟨T,hne,hT⟩ := h
  refine ⟨T,hne,fun x hx => ⟨(hT x hx).1,fun p => ?_⟩⟩
  change T (fun i => ρ i (f i (β' p i)) (x i)) = ξ (j (α' p)) (T x)
  simp only [hf, hj]
  exact (hT x hx).2 (q p)

namespace KPTraceCoverData

/-- A continuous multilinear map from the adelic block spaces nonzero
on the given summands and equivariant under the adelic power blocks. -/
def HasGlobalBlockMap (C : KPTraceCoverData hζ r c) (B : BlockShape r)
    (S : ∀ i, C.CoveredBlockSummand B i)
    (ξ : Representation ℂ (coveredLevi (P C) B) R) (Z : Submodule ℂ R) : Prop :=
  letI := C.topology
  letI := C.datum.adelicTopology
  letI : ∀ i, MeasurableSpace (LeftCosetSpace (C.coveredBlockAutomorphicSubgroup B i)) := fun _ => borel _
  HasEquivariantBlockMap (fun i => blockQuotientL2Action (S i).ν (S i).hν) (fun i => (S i).W)
    ξ Z (C.powerBlockProduct B) (MonoidHom.pi fun i =>
      (coveredBlockPowerSubgroup (P C) B n i).subtype.comp (Pi.evalMonoidHom _ i))

variable (C : KPTraceCoverData hζ (r+1) c) (v : Global.FinitePlace K)
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
  {l : Fin k → ℕ} (hs : ∑ i, (l i + 1) = r+1)
  (hk : 1 < k) (X : ∀ i, KPTraceCoverData hζ (l i + 1) c)
  (S : ∀ i, C.CoveredBlockSummand (kpLeviShape l hs) i)
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "D" => C.tameSplit v hv
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "L" => kpLeviShape l hs
local notation "κ" => (fun i : Fin k => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 (X i).hc (X i).ρ)
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v
local notation "hA" => kpFinitePlace_rootsOfUnity_pow (n := n) v
local notation "M" => leviPreimage L σ
local notation "ρ" => (fun i : Fin k => C.coveredBlockLocalAction hs X i (S i) v (Nat.succ_pos r))

/-- The BLS comparison in the twisted completion model. -/
def twistedLeviMap : NormalizedTwoCocycle.MapData (blockLeviCocycle L κ Hv c) σ (MonoidHom.id _)
    ((L).leviEmbedding Fv) :=
  blsBlockMapData_of_finiteCoefficients (F := Fv) (Nat.succ_pos r) L
    (fun i => (X i).hc (.inl v)) (C.hc (.inl v))
    (fun i => kpFinitePlaceKernelCharacter hζ v (X i).ρ) (kpFinitePlaceKernelCharacter hζ v C.ρ)
    n hn hA Hv c (fun a b => by erw [kpFinitePlaceHilbertPairing_swap hζ v a b, mul_inv_cancel])
    (fun i => WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v (X i).ρ (X i).hcoeff)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)

/-- The global Levi action at a finite place has a genuine unitary local
model whose normalized induction gives the specified spherical parameter. -/
def HasLocalizedInduction (B : BlockShape (r+1)) (ξ : Representation ℂ (coveredLevi (P C) B) R)
    (Z : Submodule ℂ R) (ϖ : Fvˣ) (u : Eigenvalues (r+1)) : Prop :=
  letI := (D).topology
  letI : MeasurableSpace G := borel _
  ∃ (Y : GenuineSmoothRep.{0,0,0} (leviPreimageCoefficientInclusion B σ) εv)
    (hY : HasUnitaryLocalModel Y.obj.representation (ξ.comp (C.twistedLeviEmbedding v B)) Z),
    let I := ((kpNormalizedInduction σ D hn εv B).obj Y).obj
    ∃ (μ : Measure G) (_ : μ.IsHaarMeasure) (hd : Module.finrank ℂ (fixedVectors I.representation
        (D).lift.range) = 1), u = C.tameModelParameter v hv μ ϖ I.representation
          (isAdmissible_kpNormalizedInduction σ D hn B εv Y hY.2.1) hd

variable {C v hv hs S} {ξ : Representation ℂ (coveredLevi (kpNumberFieldAdelicProjection C.datum)
  (kpLeviShape l hs)) R} {Z : Submodule ℂ R}

theorem HasGlobalBlockMap.atPlace (h : C.HasGlobalBlockMap L S ξ Z)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle L κ Hv c) σ (MonoidHom.id _)
      ((L).leviEmbedding Fv)) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : ∀ i, MeasurableSpace (LeftCosetSpace (C.coveredBlockAutomorphicSubgroup L i)) := fun _ => borel _
    HasEquivariantBlockMap ρ (fun i => (S i).W) (ξ.comp (C.twistedLeviEmbedding v L)) Z
      (powerBlockHom L hA κ Hv c σ m (lt_trans Nat.zero_lt_one hk))
      (blockCoverPowerSubgroup L n κ Hv c).subtype := by
  let := C.topology
  let := C.datum.adelicTopology
  let : ∀ i, MeasurableSpace (LeftCosetSpace (C.coveredBlockAutomorphicSubgroup L i)) := fun _ => borel _
  let f := fun i => (C.fullBlockEquiv L X (Nat.succ_pos r) i).toMonoidHom.comp
    ((X i).twistedEmbedding v)
  refine HasEquivariantBlockMap.restrict («ρ» := fun i => blockQuotientL2Action (S i).ν (S i).hν)
    (W := fun i => (S i).W) (ξ := ξ) (Z := Z) (α := C.powerBlockProduct L)
    (β := MonoidHom.pi fun i => (coveredBlockPowerSubgroup (P C) L n i).subtype.comp
      (Pi.evalMonoidHom _ i)) h (C.twistedLeviEmbedding v L) f _ _
    (fun p => C.localPowerTuple v hs X (blockCoverPowerCoordinates L n κ Hv c p))
    (C.twistedLeviEmbedding_powerBlockHom v hs X m _) ?_
  intro p i
  exact (C.localPowerBlock_val v hs X i (blockCoverPowerCoordinates L n κ Hv c p i)).symm

theorem HasGlobalBlockMap.blockInduction {ϖ : Fvˣ} {u : Eigenvalues (r+1)}
    (h : C.HasGlobalBlockMap L S ξ Z) (hl : C.HasLocalizedInduction v hv L ξ Z ϖ u) :
    C.HasBlockInduction v hv hs hk X S ϖ u := by
  let := (D).topology
  let : MeasurableSpace G := borel _
  obtain ⟨Y,hY,hu⟩ := hl
  let m := C.twistedLeviMap v hs X
  exact ⟨R, inferInstance, inferInstance, ξ.comp (C.twistedLeviEmbedding v L), Z, Y, m, hY,
    h.atPlace hk X m, hu⟩

end KPTraceCoverData

variable {C : KPTraceCoverData hζ (r+1) c} {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
  {S : ∀ i, C.CoveredBlockSummand (kpLeviShape l hs) i}
  {ξ : Representation ℂ (coveredLevi (kpNumberFieldAdelicProjection C.datum) (kpLeviShape l hs)) R}
  {Z : Submodule ℂ R} {V : Finset (Global.FinitePlace K)} {u : {v // v ∉ V} → Eigenvalues (r+1)}

/-- One adelic block map and spherical induction almost everywhere
suffice for a genuine proper Levi parameter. -/
theorem KPLeviParameter.of_globalBlockMap [CompactSpace (AdeleQuotient K)]
    (h1 : KPMezoAssumptionOne n (r+1) c) (hk : 1 < k)
    (X : ∀ i, KPTraceCoverData hζ (l i + 1) c) (hε : ∀ i, (X i).ε = C.ε)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (h : C.HasGlobalBlockMap (kpLeviShape l hs) S ξ Z)
    (hl : ∀ᶠ v : Global.FinitePlace K in cofinite, ∀ hvV : v ∉ V,
      ∀ (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
        {ϖ : (HeightOneSpectrum.adicAbv K v).Completionˣ},
        IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K v).Completion) ϖ →
          C.HasLocalizedInduction v hv (kpLeviShape l hs) ξ Z ϖ (u ⟨v,hvV⟩)) :
    KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) u := by
  apply KPLeviParameter.of_blockInduction (C := C) (hs := hs) (S := S) (hk := hk) (X := X) h1 hε e he
  filter_upwards [hl] with v hv hV ht ϖ hϖ
  exact h.blockInduction hk X (hv hV ht hϖ)

end Langlands.KazhdanPatterson
