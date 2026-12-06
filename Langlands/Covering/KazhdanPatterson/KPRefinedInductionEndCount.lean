import Langlands.Covering.KazhdanPatterson.KPRefinedInductionPowerEquiv
import Langlands.Covering.KazhdanPatterson.KPBlockPowerCount
import Langlands.Representation.Clifford.RestrictionEquivalenceCriterion
import Langlands.Representation.Aubert.General.InductionCentralCharacter

/-! # Endomorphisms of the relative induction on the determinant-power subgroup

Let `B` be a block shape of `r`, `S` a refinement of its blocks and `C = B.flatten S`. Let `τB` be
a metaplectic tensor product on the covered fine Levi `L` (of `C`), let `R` be its relative
normalized induction to the covered coarse Levi `M` (of `B`), and let `N` be the
determinant-power subgroup of `M` and `Z` the ambient centre in `M`.

* `Aubert.General.normalizedInductionFunctor_apply_of_mem_center`: a Levi element that is central
  in the ambient group and acts on the inducing representation by a scalar acts on the normalized
  induction by the same scalar. Applied to `R`, this gives
  `refinedCoveredInduction_apply_of_mem_coveredLeviAmbientCenter`: `Z` acts on `R` through the
  central character of `τB`.
* `nonempty_equiv_twist_of_le_ker`: a representation of `M` on which the coefficients act through
  a faithful character `ε` is isomorphic to its twist by every character trivial on `Z ⊔ N`.
  This comes from `Clifford.nonempty_equiv_twist_of_separating` and the family
  `blockScalarTwist`; faithfulness of `ε` is used for the separation of `Z ⊔ N`.
* `refinedInduction_piEquiv_blockInduction_of_piEquiv`: the argument of
  `exists_refinedInduction_piEquiv_blockInduction`, starting from a given equivalence on the
  power tuples. It keeps the number `k` of copies of that equivalence, and
  `pos_of_piEquiv_refinedExternal` shows `0 < k`.
* `finiteDimensional_finrank_end_refinedInduction_restriction_le`: if the normalized block
  inductions of the `τS i` are irreducible with central characters, then `End_N(R|_N)` has
  dimension at most `[M : Z ⊔ N]`. Write `E` for this dimension, read on the pullback to the
  product of the blockwise determinant-power preimages
  (`finiteDimensional_finrank_end_refinedInduction_restriction_eq`). The two equivalences with
  the same `k` give `k² E = c² a` and `k² d = c² b`. Here `c = [L : Z_L ⊔ φ(Q)]`, `a` and `d` are
  bounded by `finiteDimensional_finrank_end_blockPowerExternal_le` and
  `finiteDimensional_finrank_end_fineLeviPowerMap_le`, and `b` is given by
  `finiteDimensional_finrank_end_refinedExternal_eq`. Since `a ≤ b`, we get `E ≤ d ≤ c ≤ [M : Z ⊔ N]`.
* `refinedInductionEquivOfNeZero`: for an irreducible genuine representation `τC` of `M`,
  nonzero intertwiners `τC → R` and `R → τC` make the first one an equivalence
  (`Clifford.equivOfFinrankRestrictionEndLe`).
-/

noncomputable section

namespace Langlands.Aubert.General

open CategoryTheory

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U)
  (hU : IsClosed (U : Set G))

/-- A Levi element that is central in the ambient group and acts on the inducing representation
by a scalar acts on the normalized induction by the same scalar. -/
theorem normalizedInductionFunctor_apply_of_mem_center (A : SmoothRep.{0, uG, uV} ℂ M) (m : M)
    (hm : (m : G) ∈ Subgroup.center G) (a : ℂ) (hact : ∀ v : A, A.representation m v = a • v)
    (f : (normalizedInductionFunctor h hU).obj A) :
    ((normalizedInductionFunctor h hU).obj A).representation (m : G) f = a • f := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change Induction.eval P (inducingRepresentation h hU A) f (x * (m : G)) =
    a • Induction.eval P (inducingRepresentation h hU A) f x
  rw [Subgroup.mem_center_iff.mp hm x]
  let p : P := ⟨m, h.levi_le m.property⟩
  change Induction.eval P (inducingRepresentation h hU A) f ((p : G) * x) = _
  rw [normalizedInductionFunctor_covariant h hU A f p x,
    closedHalfCharacter_eq_one_of_mem_center U P hU h.le_normalizer p hm,
    Units.val_one, one_smul, h.projection_levi]
  exact hact _

end Langlands.Aubert.General

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open Clifford (piRepresentation)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : Geometric.BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "σ" => (G) r
local notation "C" => B.flatten S
local notation "κ" => fun i => K (B.size i)
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "Mᵢ" => fun i => leviPreimage (S i) ((G) (B.size i))
local notation "Q" => (blockCoverPowerSubgroup B n κ H c).subgroupOf (Subgroup.pi Set.univ Mᵢ)

variable (hn : (n : F) ≠ 0)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))

/-- The ambient centre, viewed in the covered coarse Levi, acts on the relative normalized
induction of a representation of the covered fine Levi through the character by which it acts on
that representation. -/
theorem refinedCoveredInduction_apply_of_mem_coveredLeviAmbientCenter
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (A : letI := (D r).topology; SmoothRep.{0, u, u} ℂ (leviPreimage C σ))
    (hAω : letI := (D r).topology; ∀ (z : Subgroup.center (σ).Extension) (v : A),
      A.representation ⟨z, center_le_leviPreimage C σ z.property⟩ v = (ω z : ℂ) • v)
    (z : coveredLeviAmbientCenter B σ)
    (f : letI := (D r).topology; (refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj A) :
    letI := (D r).topology
    ((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj A).representation z f =
      (coveredLeviCenterCharacter B σ ω z : ℂ) • f := by
  let : TopologicalSpace (σ).Extension := (D r).topology
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup (σ).Extension := (D r).nonarchimedeanGroup
  let : LocallyCompactSpace (leviPreimage B σ) := coveredLeviLocallyCompactSpace B σ (D r)
  have hz : ((z : leviPreimage B σ) : (σ).Extension) ∈ Subgroup.center (σ).Extension :=
    Subgroup.mem_subgroupOf.mp z.property
  let m : (leviPreimage C σ).subgroupOf (leviPreimage B σ) :=
    ⟨z, Subgroup.mem_subgroupOf.mpr (center_le_leviPreimage C σ hz)⟩
  have hm : (m : leviPreimage B σ) ∈ Subgroup.center (leviPreimage B σ) :=
    Subgroup.mem_center_iff.mpr fun g => Subtype.ext (Subgroup.mem_center_iff.mp hz g.val)
  exact Aubert.General.normalizedInductionFunctor_apply_of_mem_center
    (refinedCoveredDecomposition B S σ (D r) hn) _ _ m hm _ (fun v => hAω ⟨_, hz⟩ v) f

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

include hn in
/-- **Twist invariance of genuine representations of the covered Levi.** Under the torus law,
with `H` skew-symmetric with radical the `n`-th powers, a representation of the covered Levi on
which the coefficients act through the faithful character `ε` is isomorphic to its twist by every
character trivial on the ambient centre and the determinant-power subgroup. -/
theorem nonempty_equiv_twist_of_le_ker
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
    (hr : 0 < r)
    (hG : ∀ (s : ℕ) (t u : Fin s → Fˣ),
      (G) s (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (leviPreimage B σ) V)
    (hρ : ∀ (a : rootsOfUnity n F) (v : V),
      ρ (leviPreimageCoefficientInclusion B σ a) v = (ε.val a : ℂ) • v)
    (χ : leviPreimage B σ →* ℂˣ)
    (hχ : coveredLeviAmbientCenter B σ ⊔ coveredLeviPowerSubgroup B n σ ≤ χ.ker) :
    Nonempty (ρ.Equiv (Langlands.twist χ ρ)) := by
  have : (coveredLeviPowerSubgroup B n σ).FiniteIndex := coveredLeviPowerSubgroup_finiteIndex B n σ hn
  have : (coveredLeviAmbientCenter B σ ⊔ coveredLeviPowerSubgroup B n σ).FiniteIndex :=
    Subgroup.finiteIndex_of_le le_sup_right
  have hτ : ∀ (i : Fin B.length) (t u : Fin (B.size i) → Fˣ),
      twistedBlockCocycle B κ H c i (diagonalUnits t, diagonalUnits u) = torusPairing H c t u :=
    fun i => hG (B.size i)
  exact Clifford.nonempty_equiv_twist_of_separating (coveredLeviPowerSubgroup B n σ) ρ
    (coveredLeviAmbientCenter B σ)
    (commutatorElement_mem_coveredLeviPowerSubgroup B n σ) (blockScalarTwist B c κ H σ ε.val)
    (fun μ => sup_le
      (fun y hy => blockScalarTwist_eq_one_of_mem_center B c κ H σ m ε.val μ y hy)
      (fun y hy => blockScalarTwist_eq_one_of_mem_power B c κ H σ ε.val hτ hskew n hn hA μ y hy))
    (mem_sup_of_blockScalarTwist_eq_one B c κ H σ ε.val hτ hskew n hn hA hr (hG r) hrad
      ε.property)
    (nonempty_equiv_twist_blockScalarTwist B c κ H σ m ε.val ρ hρ) χ hχ

variable (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (hB : 0 < B.length)
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((S i).leviEmbedding F))
  (m₀ : NormalizedTwoCocycle.MapData
    (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((B.flatten S).leviEmbedding F))
  (hS : ∀ i, 0 < (S i).length) (hC : 0 < (B.flatten S).length)
  (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1) (hm₀ : ∀ g, m₀.cochain g = 1)
  (τS : ∀ i : Fin B.length,
    KPGenuineLeviSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
      (D (B.size i)).topology ε (S i))
  (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))

local notation "η" => fun i j => K ((S i).size j)
local notation "η₀" => fun k => K ((C).size k)
local notation "αᵢ" => nestedRankRep B S K H c ε D α
local notation "φQ" => fineLeviPowerMap B S K H c m hB
local notation "ρS" =>
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  (FiniteTensor.external fun i => (τS i).obj.representation).comp
    (FiniteTensor.productSubgroupCoordinates Mᵢ)
local notation "IS" => fun i => (kpNormalizedInduction ((G) (B.size i)) (D (B.size i)) hn ε (S i)).obj (τS i)

set_option maxHeartbeats 400000 in
/-- **Powers of the relative induction from powers on the power tuples.** An equivalence between
`k` copies of the pullback of `τB` to the power tuples and `[L : Z ⊔ φ(Q)]` copies of the
restricted external tensor product of the `τS i` induces an equivalence, with the same `k`,
between `k` copies of the relative normalized induction of `τB`, restricted to the
determinant-power subgroup and pulled back to the product of the blockwise determinant-power
preimages, and `[L : Z ⊔ φ(Q)]` copies of the external tensor product of the restrictions of the
normalized block inductions of the `τS i`. -/
theorem refinedInduction_piEquiv_blockInduction_of_piEquiv
    (τB : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε C) (k : ℕ)
    (e : letI := (D r).topology
      Representation.Equiv
        (piRepresentation fun _ : Fin k => τB.obj.representation.comp (φQ))
        (piRepresentation fun _ : Fin (coveredLeviAmbientCenter C σ ⊔ (φQ).range).index =>
          (ρS).comp (Q).subtype)) :
    letI : TopologicalSpace (σ).Extension := (D r).topology
    letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
    Nonempty (Representation.Equiv
      (piRepresentation fun _ : Fin k =>
        ((((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj τB.obj).representation.comp
          (coveredLeviPowerOpenSubgroup B n σ hn (D r)).toSubgroup.subtype).comp
            (coarsePowerQuotient B σ (D r) hn κ H c m hB)))
      (piRepresentation fun _ : Fin (coveredLeviAmbientCenter C σ ⊔ (φQ).range).index =>
        FiniteTensor.external fun i =>
          ((IS) i).obj.representation.comp (powerFactorPreimage B n κ H c i).subtype)) := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let : IsTopologicalGroup (σ).Extension := (D r).isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup (σ).Extension := (D r).nonarchimedeanGroup
  let : ∀ i, IsTopologicalGroup ((G) (B.size i)).Extension := fun i => (D (B.size i)).isTopologicalGroup
  let : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
  let : ∀ i, LocallyCompactSpace ((G) (B.size i)).Extension :=
    fun i => (D (B.size i)).locallyCompactSpace
  let e' : (piRepresentation fun _ : Fin k =>
      τB.obj.representation.comp (blockPowerLeviQuotient B S σ κ H c m hB)).Equiv
      (piRepresentation fun _ : Fin (coveredLeviAmbientCenter C σ ⊔ (φQ).range).index =>
        (FiniteTensor.external fun i => (τS i).obj.representation).comp
          (blockPowerLeviCoordinates B S κ H c)) :=
    Clifford.equivComp e (blockPowerLeviToRefinedPower B S K H c)
  let e'' := Induction.smoothInducedTwistCompPiEquiv
    ((blockPowerHalfModulus B S hn κ H c (fun i => D (B.size i))).comp
      (blockPowerLeviProjection B S hn κ H c (fun i => D (B.size i))))
    (blockPowerLeviProjection B S hn κ H c (fun i => D (B.size i))) e'
  exact ⟨(Clifford.piRepresentationCongr fun _ =>
    refinedInductionPowerTwistEquiv B S σ (D r) hn κ H c m (fun i => D (B.size i)) hB
      τB.obj).trans (e''.trans (Clifford.piRepresentationCongr fun _ =>
        (blockInductionPowerTwistEquiv B S hn κ H c (fun i => D (B.size i)) ε B.positive
          τS).symm))⟩

/-- The arithmetic of two endomorphism relations: from `k² E = c² a`, `k² d = c² b`, `a ≤ b`,
`0 < b` and `0 < k` follows `E ≤ d`. -/
private theorem le_of_endomorphism_relations {k E a b B d c : ℕ} (hk : 0 < k)
    (hE : k * k * E = c * c * a) (hd : k * k * d = c * c * b) (hbB : b = B) (ha : a ≤ B)
    (hB : 0 < B) : E ≤ d := by
  subst hbB
  have h1 : k * k * (E * b) = k * k * (d * a) := by
    calc k * k * (E * b) = (k * k * E) * b := by ring
      _ = (c * c * a) * b := by rw [hE]
      _ = (c * c * b) * a := by ring
      _ = (k * k * d) * a := by rw [hd]
      _ = k * k * (d * a) := by ring
  have h2 : E * b = d * a := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hk hk) h1
  have h3 : E * b ≤ d * b := h2 ▸ Nat.mul_le_mul_left d ha
  exact le_of_mul_le_mul_right h3 hB

/-- The endomorphisms of the restriction of the relative normalized induction to the
determinant-power subgroup are those of its pullback along the surjective power presentation
`coarsePowerQuotient`. -/
theorem finiteDimensional_finrank_end_refinedInduction_restriction_eq
    (A : letI := (D r).topology; SmoothRep.{0, u, u} ℂ (leviPreimage C σ))
    (hfd : letI := (D r).topology
      FiniteDimensional ℂ (IntertwiningMap
        ((((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj A).representation.comp
          (coveredLeviPowerOpenSubgroup B n σ hn (D r)).toSubgroup.subtype).comp
            (coarsePowerQuotient B σ (D r) hn κ H c m hB))
        ((((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj A).representation.comp
          (coveredLeviPowerOpenSubgroup B n σ hn (D r)).toSubgroup.subtype).comp
            (coarsePowerQuotient B σ (D r) hn κ H c m hB)))) :
    letI := (D r).topology
    FiniteDimensional ℂ (IntertwiningMap
        (((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj A).representation.comp
          (coveredLeviPowerSubgroup B n σ).subtype)
        (((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj A).representation.comp
          (coveredLeviPowerSubgroup B n σ).subtype)) ∧
      Module.finrank ℂ (IntertwiningMap
        (((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj A).representation.comp
          (coveredLeviPowerSubgroup B n σ).subtype)
        (((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj A).representation.comp
          (coveredLeviPowerSubgroup B n σ).subtype)) =
      Module.finrank ℂ (IntertwiningMap
        ((((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj A).representation.comp
          (coveredLeviPowerOpenSubgroup B n σ hn (D r)).toSubgroup.subtype).comp
            (coarsePowerQuotient B σ (D r) hn κ H c m hB))
        ((((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj A).representation.comp
          (coveredLeviPowerOpenSubgroup B n σ hn (D r)).toSubgroup.subtype).comp
            (coarsePowerQuotient B σ (D r) hn κ H c m hB))) := by
  let : TopologicalSpace (σ).Extension := (D r).topology
  have := hfd
  let T := Clifford.compIntertwiningMapEquivOfSurjective
    (coarsePowerQuotient B σ (D r) hn κ H c m hB)
    (coarsePowerQuotient_surjective B σ (D r) hn κ H c m hB)
    (((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj A).representation.comp
      (coveredLeviPowerOpenSubgroup B n σ hn (D r)).toSubgroup.subtype)
    (((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj A).representation.comp
      (coveredLeviPowerOpenSubgroup B n σ hn (D r)).toSubgroup.subtype)
  exact ⟨LinearEquiv.finiteDimensional T, T.finrank_eq.symm⟩

include hn hS hC hm hmᵢ hm₀ in
/-- If the irreducible `τS i` are given, the number `k` of copies of the pullback of `τB` in an
equivalence with `[L : Z ⊔ φ(Q)]` copies of the restricted external tensor product of the `τS i`
is positive. -/
theorem pos_of_piEquiv_refinedExternal
    (hτS : ∀ i, letI := (D (B.size i)).topology; (τS i).obj.IsIrreducible)
    (τB : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε C) (k : ℕ)
    (e : letI := (D r).topology
      Representation.Equiv
        (piRepresentation fun _ : Fin k => τB.obj.representation.comp (φQ))
        (piRepresentation fun _ : Fin (coveredLeviAmbientCenter C σ ⊔ (φQ).range).index =>
          (ρS).comp (Q).subtype)) :
    0 < k := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  have := finiteIndex_sup_range_fineLeviPowerMap B S K H c m hB hn mᵢ m₀ hS hC hm hmᵢ hm₀
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exfalso
    subst hk
    have hirr := isIrreducible_refinedExternal B S K H c hn ε D τS hτS
    have hnt : Nontrivial (PiTensorProduct ℂ fun i => (τS i).obj) :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ (Subgroup.pi Set.univ Mᵢ))
        (Representation.asModule (ρS))
    obtain ⟨v, hv⟩ := exists_ne (0 : PiTensorProduct ℂ fun i => (τS i).obj)
    have hc0 := Subgroup.FiniteIndex.index_ne_zero
      (H := coveredLeviAmbientCenter C σ ⊔ (φQ).range)
    have h0 : e.toLinearEquiv.symm (fun _ => v) = e.toLinearEquiv.symm 0 := Subsingleton.elim _ _
    exact hv (congrFun (e.toLinearEquiv.symm.injective h0) ⟨0, Nat.pos_of_ne_zero hc0⟩)
  · exact hk

include hm hmᵢ hm₀ in
set_option maxHeartbeats 1600000 in
/-- **Endomorphism count for the relative induction.** Under the hypotheses of
`exists_piRepresentation_equiv_metaplecticTensor_comp`, with the compatibility
`RefinedPowerCentralCompatible`, assume that each normalized block induction `IS i` of `τS i` is
irreducible with the centre acting through `ωS i`. Then the endomorphisms of the restriction of
the relative normalized induction `R` of `τB` to the determinant-power subgroup `N` of the covered
coarse Levi `M` form a finite-dimensional space of dimension at most `[M : Z ⊔ N]`, where `Z` is
the ambient centre. -/
theorem finiteDimensional_finrank_end_refinedInduction_restriction_le (hr : 0 < r)
    (hG : ∀ (s : ℕ) (t u : Fin s → Fˣ),
      (G) s (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    (ωS : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hτS : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n ((G) (B.size i)) hn (D (B.size i)) ε
      ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i) ((αᵢ) i) (ωS i) (τS i))
    (hα : ∀ k, letI := (D ((C).size k)).topology; (α k).obj.IsIrreducible)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τB : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε C)
    (hτB : IsGenuineMetaplecticTensorProduct C n σ hn (D r) ε η₀ H c m₀ hA
      (fun k => D ((C).size k)) hC α ω τB)
    (hcompat : RefinedPowerCentralCompatible B S K H c m hB ε D τS ω)
    (hIS : ∀ i, letI := (D (B.size i)).topology; ((IS) i).obj.IsIrreducible)
    (hISω : ∀ i (z : Subgroup.center ((G) (B.size i)).Extension) (v : ((IS) i).obj),
      letI := (D (B.size i)).topology
      ((IS) i).obj.representation z v = (ωS i z : ℂ) • v) :
    letI : TopologicalSpace (σ).Extension := (D r).topology
    FiniteDimensional ℂ (IntertwiningMap
        (((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj τB.obj).representation.comp
          (coveredLeviPowerSubgroup B n σ).subtype)
        (((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj τB.obj).representation.comp
          (coveredLeviPowerSubgroup B n σ).subtype)) ∧
      Module.finrank ℂ (IntertwiningMap
        (((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj τB.obj).representation.comp
          (coveredLeviPowerSubgroup B n σ).subtype)
        (((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj τB.obj).representation.comp
          (coveredLeviPowerSubgroup B n σ).subtype)) ≤
        (coveredLeviAmbientCenter B σ ⊔ coveredLeviPowerSubgroup B n σ).index := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  obtain ⟨k, ⟨e⟩⟩ := exists_piRepresentation_equiv_metaplecticTensor_comp B S K H c m hB hn ε D
    mᵢ m₀ hS hC hm hmᵢ hm₀ τS α hr hG hskew hrad ωS hτS hα ω τB hτB hcompat
  have hk := pos_of_piEquiv_refinedExternal B S K H c hn D ε m hB mᵢ m₀ hS hC hm hmᵢ hm₀ τS
    (fun i => (hτS i).1) τB k e
  obtain ⟨e₂⟩ := refinedInduction_piEquiv_blockInduction_of_piEquiv B S K H c hn D ε m hB τS τB k e
  -- the refined count `b = [∏ᵢ Mᵢ : Ẑ ⊔ Q]`, with `Ẑ` the product of the block centres viewed
  -- in the product `∏ᵢ Mᵢ` of the covered refined Levis, and the fine relation `k² d = c² b`
  have hb := finiteDimensional_finrank_end_refinedExternal_eq B S K H c hn ε D mᵢ τS hG hskew hrad
    (fun i => (hτS i).1) ωS (fun i => (hτS i).2.1)
  have : FiniteDimensional ℂ (IntertwiningMap ((ρS).comp (Q).subtype) ((ρS).comp (Q).subtype)) :=
    hb.1
  have hfine := Clifford.finiteDimensional_finrank_end_of_piEquiv hk e
  have hd := (finiteDimensional_finrank_end_fineLeviPowerMap_le B S K H c m hB hn ε D mᵢ m₀ hS hC
    hm hmᵢ hm₀ ω τB hτB.1 (fun z v => hτB.2.1 (coveredLeviAmbientCenterEquiv C σ z) v)).2
  -- the block bound `a ≤ [Ĝ : Ẑ ⊔ N̂]` and the refined relation `k² E = c² a`
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have : ∀ i, (((IS) i).obj.representation).IsIrreducible := hIS
  have ha := finiteDimensional_finrank_end_blockPowerExternal_le B K H c hn
    (fun i => ((IS) i).obj.representation)
    (fun i => localSplit_rank_le_aleph0 _ (D (B.size i)) _ ((IS) i).obj.isSmooth (hIS i)) ωS hISω
  have : FiniteDimensional ℂ (IntertwiningMap
      (FiniteTensor.external fun i =>
        ((IS) i).obj.representation.comp (powerFactorPreimage B n κ H c i).subtype)
      (FiniteTensor.external fun i =>
        ((IS) i).obj.representation.comp (powerFactorPreimage B n κ H c i).subtype)) := ha.1
  have hrefined := Clifford.finiteDimensional_finrank_end_of_piEquiv hk e₂
  have := finiteIndex_refinedPowerSubgroup B S K H c hn
  have : (((Subgroup.pi Set.univ fun i => Subgroup.center ((G) (B.size i)).Extension).subgroupOf
      (Subgroup.pi Set.univ Mᵢ)) ⊔ Q).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  have hidx := index_sup_blockCoverPowerSubgroup_le B S K H c
  have hcc := index_sup_range_fineLeviPowerMap_le B S K H c m hB hn
  -- descend along the surjective power presentation
  have hdesc := finiteDimensional_finrank_end_refinedInduction_restriction_eq B S K H c hn D m hB
    τB.obj hrefined.1
  refine ⟨hdesc.1, ?_⟩
  rw [hdesc.2]
  exact (le_of_endomorphism_relations hk hrefined.2 hfine.2 hb.2 (ha.2.trans hidx)
    (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)).trans (hd.trans hcc)

/-- **The metaplectic tensor product as the relative induction.** Under the hypotheses of
`finiteDimensional_finrank_end_refinedInduction_restriction_le`, let `τC` be an irreducible
genuine representation of the covered coarse Levi. Nonzero intertwiners `f` from `τC` to the
relative normalized induction `R` of `τB` and `g` from `R` to `τC` make `f` an equivalence. -/
def refinedInductionEquivOfNeZero (hr : 0 < r)
    (hG : ∀ (s : ℕ) (t u : Fin s → Fˣ),
      (G) s (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    (ωS : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hτS : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n ((G) (B.size i)) hn (D (B.size i)) ε
      ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i) ((αᵢ) i) (ωS i) (τS i))
    (hα : ∀ k, letI := (D ((C).size k)).topology; (α k).obj.IsIrreducible)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τB : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε C)
    (hτB : IsGenuineMetaplecticTensorProduct C n σ hn (D r) ε η₀ H c m₀ hA
      (fun k => D ((C).size k)) hC α ω τB)
    (hcompat : RefinedPowerCentralCompatible B S K H c m hB ε D τS ω)
    (hIS : ∀ i, letI := (D (B.size i)).topology; ((IS) i).obj.IsIrreducible)
    (hISω : ∀ i (z : Subgroup.center ((G) (B.size i)).Extension) (v : ((IS) i).obj),
      letI := (D (B.size i)).topology
      ((IS) i).obj.representation z v = (ωS i z : ℂ) • v)
    (τC : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε B)
    (hτC : letI := (D r).topology; τC.obj.IsIrreducible)
    (f : letI := (D r).topology; τC.obj.representation.IntertwiningMap
      ((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj τB.obj).representation)
    (hf : f ≠ 0)
    (g : letI := (D r).topology;
      ((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj τB.obj).representation.IntertwiningMap
        τC.obj.representation)
    (hg : g ≠ 0) :
    letI := (D r).topology
    τC.obj.representation.Equiv
      ((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj τB.obj).representation :=
  letI : TopologicalSpace (σ).Extension := (D r).topology
  haveI : τC.obj.representation.IsIrreducible := hτC
  haveI : (coveredLeviPowerSubgroup B n σ).FiniteIndex := coveredLeviPowerSubgroup_finiteIndex B n σ hn
  haveI : (coveredLeviAmbientCenter B σ ⊔ coveredLeviPowerSubgroup B n σ).FiniteIndex :=
    Subgroup.finiteIndex_of_le le_sup_right
  have hcount := finiteDimensional_finrank_end_refinedInduction_restriction_le B S K H c hn D ε m hB
    mᵢ m₀ hS hC hm hmᵢ hm₀ τS α hr hG hskew hrad ωS hτS hα ω τB hτB hcompat hIS hISω
  haveI := hcount.1
  Clifford.equivOfFinrankRestrictionEndLe (coveredLeviPowerSubgroup B n σ)
    ((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj τB.obj).representation
    τC.obj.representation (coveredLeviAmbientCenter B σ)
    (commutatorElement_mem_coveredLeviPowerSubgroup B n σ) (coveredLeviCenterCharacter B σ ω)
    (refinedCoveredInduction_apply_of_mem_coveredLeviAmbientCenter B S K H c hn D ω τB.obj
      (fun z v => hτB.2.1 z v))
    (fun χ hχ => nonempty_equiv_twist_of_le_ker B K H c hn ε m hr hG hskew hrad
      τC.obj.representation (fun a v => τC.property a v) χ hχ)
    f hf g hg hcount.2

end Langlands.KazhdanPatterson
