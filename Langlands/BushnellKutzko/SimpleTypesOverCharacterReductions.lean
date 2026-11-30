import Langlands.BushnellKutzko.SimpleTypesOverCharacterShifts
import Langlands.BushnellKutzko.SimpleTypesOverCharacterLayerMaps
import Langlands.BushnellKutzko.SimpleCharacterTransferRelative
import Langlands.BushnellKutzko.SplitTypeJacquet.CentralizerChain
import Langlands.BushnellKutzko.SplitTypeJacquet.ProductQuotient

/-! # Comparison of the finite layer reductions for a common character -/

noncomputable section

open IsLocalRing ValuativeRel Langlands.Group.RelativeWeyl
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ
local notation "H[" S "," q "]" => simpleHGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q) 1
local notation "J[" S "," q "]" => simpleJ (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q)
local notation "J₁[" S "," q "]" => simpleJGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q) 1
local notation "U[" S "]" => relativeUnitFiltration (Stratum.chain S) (Stratum.b S) 0
local notation "C[" ψ "," S "," q "]" => simpleCharacters ψ (Stratum.chain S) (Stratum.n S)
  (Stratum.b S) (Stratum.DefiningSequenceChoice.tail q) 0

section RelativeUnits

/-- A unit of either centralizer order represents the same coset of the first `J` group
as some unit of the other centralizer order, provided the `J` groups agree. -/
theorem exists_relativeUnit_mul_simpleJOne (S T : Stratum 𝒪[F] F V)
    (q : S.DefiningSequenceChoice) (q' : T.DefiningSequenceChoice)
    (hr : S.r = 0) (hs : S.IsSimple) (hJ : J[S,q] = J[T,q']) (u' : U[T]) :
    ∃ u : U[S], ∃ y ∈ J₁[S,q], (u : G) * y = (u' : G) := by
  have hu : (u' : G) ∈ J[S,q] := hJ.symm ▸ relativeUnitFiltration_le_simpleJ _ _ _ _ u'.2
  rw [SplitTypeJacquet.simpleJ_eq_sup S hr hs q] at hu
  change (u' : G) ∈ ((U[S] ⊔ J₁[S,q] : Subgroup G) : Set G) at hu
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _
    (SplitTypeJacquet.relativeUnits_le_normalizer_simpleJOne S hr hs q)] at hu
  obtain ⟨u, hu, y, hy, h⟩ := hu
  exact ⟨⟨u, hu⟩, y, hy, h⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Relative units lift to the relative chain's order units without changing their action. -/
theorem exists_relativeUnitLift (L : LatticeChain 𝒪[F] F V) (β : A)
    (hE : IsField (elementAlgebra β)) :
    letI := hE.toField
    ∀ {O : Type*} [CommRing O] [Algebra O (elementAlgebra β)] [Module O V]
      [IsScalarTower O (elementAlgebra β) V]
      (D : LatticeChain O (elementAlgebra β) V),
      (∀ i v, v ∈ D.lattice i ↔ v ∈ L.lattice i) →
      ∃ r : relativeUnitFiltration L β 0 →* D.unitFiltration 0,
        ∀ u v, (r u : (Module.End (elementAlgebra β) V)ˣ).val v = ((u : G) : A) v := by
  let := hE.toField
  intro O _ _ _ _ D hD
  let j : relativeUnitFiltration L β 0 →* centralizerUnitGroup β :=
    Subgroup.inclusion inf_le_left
  let ι := relativeEndUnitEquiv β hE
  let r : relativeUnitFiltration L β 0 →* (Module.End (elementAlgebra β) V)ˣ :=
    ι.symm.toMonoidHom.comp j
  have hr (u : relativeUnitFiltration L β 0) : relativeEndUnits (elementAlgebra β) (r u) = (u : G) :=
    congrArg Subtype.val (ι.apply_symm_apply (j u))
  refine ⟨r.codRestrict (D.unitFiltration 0) fun u =>
    (L.mem_unitFiltration_restrictScalars_iff D hD 0 (r u)).mp (hr u ▸ u.2.2), ?_⟩
  exact fun u v => LinearMap.congr_fun (congrArg Units.val (hr u)) v

/-- Actions of relative units in the same first `J` coset coincide on the target layers. -/
theorem sub_apply_mem_next_lattice_of_mul_simpleJOne (S T : Stratum 𝒪[F] F V)
    (q : S.DefiningSequenceChoice) (ho : S.chain.order = T.chain.order)
    (u : U[S]) (u' : U[T]) {y : G} (hy : y ∈ J₁[S,q]) (huy : (u : G) * y = (u' : G))
    (j : ℤ) {w : V} (hw : w ∈ T.chain.lattice j) :
    ((u' : G) : A) w - ((u : G) : A) w ∈ T.chain.lattice (j + 1) := by
  have hy₁ : y ∈ T.chain.unitFiltration 1 := by
    rw [← LatticeChain.unitFiltration_eq_of_order_eq ho]
    exact simpleJGroup_le_unitFiltration _ _ _ _ _ hy
  have hu₀ : (u : G) ∈ T.chain.unitFiltration 0 :=
    LatticeChain.unitFiltration_eq_of_order_eq ho ▸ u.2.2
  have hh := T.chain.apply_mem_lattice_of_mem_unitFiltration hu₀ _
    (T.chain.unitFiltration_one_sub_mem hy₁ hw)
  rw [map_sub] at hh
  simpa only [← huy, Units.val_mul, Module.End.mul_apply] using hh

end RelativeUnits

section LayerReductions

variable {K O : Type*} [Field K] [CommRing O] [IsLocalRing O] [Algebra O K]
  [Module K V] [Module O V] [IsScalarTower O K V]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Write the action of an ambient subgroup on a relative chain in prescribed bases. -/
theorem exists_layerReduction_of_lift (D : LatticeChain O K V) (U : Subgroup G)
    (hU : ∀ u ∈ U, ∀ (i : ℤ) (v : V), v ∈ D.lattice i → (u : A) v ∈ D.lattice i)
    (r : U →* D.unitFiltration 0)
    (hr : ∀ (u : U) (v : V), (r u : (Module.End K V)ˣ).val v = ((u : G) : A) v)
    {e f : ℕ} (he : e = D.period)
    (b : ∀ i : Fin e, Module.Basis (Fin f) (ResidueField O) (D.Layer ((i : ℕ) : ℤ))) :
    ∃ φ : U →* (Fin e → GeneralLinear f (ResidueField O)), IsLayerReduction D U hU b φ := by
  subst e
  let φ := (D.layerReduction (d := fun _ => f) b).comp r
  refine ⟨φ, fun u i v hv => ?_⟩
  have h := D.layerReduction_spec b (r u) i v hv
  change (b i).equivFun (D.intervalMk _ _ (((u : G) : A) v) _) =
    (φ u i : Matrix (Fin f) (Fin f) (ResidueField O)).mulVec ((b i).equivFun (D.intervalMk _ _ v hv))
  rw [← SplitTypeJacquet.equivFun_toLin', show φ u i = D.layerReduction b (r u) i from rfl, h]
  exact congrArg (b i).equivFun (D.intervalMk_congr (hr u v).symm _ _)

private theorem basisTransport_apply {k k' M M' : Type*} [Field k] [Field k']
    [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k' M'] {f : ℕ}
    (γ : k ≃+* k') (τ : M ≃+ M') (hτ : ∀ c x, τ (c • x) = γ c • τ x)
    (b : Module.Basis (Fin f) k M) (a : Fin f) : basisTransport γ τ hτ b a = τ (b a) := by
  apply (basisTransport γ τ hτ b).equivFun.injective
  rw [basisTransport_equivFun]
  ext j
  by_cases h : a = j <;> simp [Module.Basis.equivFun_self, h]

variable {K' O' : Type*} [Field K'] [CommRing O'] [IsLocalRing O'] [Algebra O' K']
  [Module K' V] [Module O' V] [IsScalarTower O' K' V]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Semilinear layer equivalences identify reductions of units whose actions coincide
modulo the next lattice. The target bases are the images of the source bases. -/
theorem layerReduction_eq_of_comparison
    (C : LatticeChain O K V) (D : LatticeChain O' K' V) (U U' : Subgroup G)
    (hU : ∀ u ∈ U, ∀ (i : ℤ) (v : V), v ∈ C.lattice i → (u : A) v ∈ C.lattice i)
    (hU' : ∀ u ∈ U', ∀ (i : ℤ) (v : V), v ∈ D.lattice i → (u : A) v ∈ D.lattice i)
    {e f : ℕ} (s : Fin e ≃ Fin e) (a : Fin e → Kˣ)
    (hmem : ∀ (i : Fin e) (v : V),
      (a i : K) • v ∈ D.lattice ((i : ℕ) : ℤ) ↔ v ∈ C.lattice ((s i : ℕ) : ℤ))
    (γ : ResidueField O ≃+* ResidueField O')
    (τ : ∀ i : Fin e, C.Layer ((s i : ℕ) : ℤ) ≃+ D.Layer ((i : ℕ) : ℤ))
    (hτ : ∀ i (c : ResidueField O) (x : C.Layer ((s i : ℕ) : ℤ)), τ i (c • x) = γ c • τ i x)
    (hmk : ∀ i v (hv : v ∈ C.lattice ((s i : ℕ) : ℤ)),
      τ i (C.intervalMk _ _ v hv) = D.intervalMk _ _ ((a i : K) • v) ((hmem i v).mpr hv))
    (b : ∀ i : Fin e, Module.Basis (Fin f) (ResidueField O) (C.Layer ((i : ℕ) : ℤ)))
    (φ : U →* (Fin e → GeneralLinear f (ResidueField O))) (hφ : IsLayerReduction C U hU b φ)
    (φ' : U' →* (Fin e → GeneralLinear f (ResidueField O')))
    (hφ' : IsLayerReduction D U' hU' (fun i => basisTransport γ (τ i) (hτ i) (b (s i))) φ')
    (u : U) (u' : U')
    (hcomm : ∀ i v, ((u : G) : A) ((a i : K) • v) = (a i : K) • (((u : G) : A) v))
    (hclose : ∀ (j : ℤ) (w : V), w ∈ D.lattice j →
      ((u' : G) : A) w - ((u : G) : A) w ∈ D.lattice (j + 1)) (i : Fin e) :
    φ' u' i = generalLinearMapEquiv γ f (φ u (s i)) := by
  apply Units.ext
  ext row col
  obtain ⟨v, hv, hvc⟩ := C.intervalMk_surjective ((s i : ℕ) : ℤ) (((s i : ℕ) : ℤ) + 1) (b (s i) col)
  let w := (a i : K) • v
  have hw : w ∈ D.lattice ((i : ℕ) : ℤ) := (hmem i v).mpr hv
  have hwc : D.intervalMk _ _ w hw = basisTransport γ (τ i) (hτ i) (b (s i)) col := by
    rw [← hmk i v hv, hvc]
    exact (basisTransport_apply γ (τ i) (hτ i) (b (s i)) col).symm
  have huv : ((u : G) : A) v ∈ C.lattice ((s i : ℕ) : ℤ) := hU u u.2 _ _ hv
  have hu'w : ((u' : G) : A) w ∈ D.lattice ((i : ℕ) : ℤ) := hU' u' u'.2 _ _ hw
  have hact : D.intervalMk _ _ (((u' : G) : A) w) hu'w =
      τ i (C.intervalMk _ _ (((u : G) : A) v) huv) := by
    rw [hmk, D.intervalMk_eq_iff, ← hcomm]
    exact hclose _ w hw
  have hrow := congrFun (hφ' u' i w hw) row
  rw [hact, basisTransport_equivFun, hφ u (s i) v hv, hvc, hwc] at hrow
  dsimp only at hrow
  rw [SplitTypeJacquet.mulVec_equivFun_self, SplitTypeJacquet.mulVec_equivFun_self] at hrow
  rw [generalLinearMapEquiv_apply_apply]
  exact hrow.symm

end LayerReductions

variable [FiniteDimensional F V]

set_option maxHeartbeats 1400000 in
/-- Match layer reductions for a common character through a single residue-field isomorphism
and the cyclic permutation of the layers. A unit of either relative order has the same
reduction as a unit in the corresponding first `J` coset, in the matched coordinates. -/
theorem exists_layerReduction_of_characterPair_eq
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (S T : Stratum 𝒪[F] F V) (q : S.DefiningSequenceChoice) (q' : T.DefiningSequenceChoice)
    (hr : S.r = 0) (hr' : T.r = 0) (hs : S.IsSimple) (ht : T.IsSimple)
    (ho : S.chain.order = T.chain.order) (hn : S.n = T.n) (hP : IsPrincipalOrder S.chain.order)
    {θ : H[S,q] →* ℂˣ} {θ' : H[T,q'] →* ℂˣ} (hθ : θ ∈ C[ψF,S,q])
    (hθ' : θ' ∈ C[ψF,T,q']) (hp : (⟨_, θ⟩ : CharacterPair G) = ⟨_, θ'⟩) :
    let := hs.1.1.fst.toField
    let := ht.1.1.fst.toField
    let := S.chain.finiteDimensional_subfield (elementAlgebra S.b)
    let := T.chain.finiteDimensional_subfield (elementAlgebra T.b)
    let := subfieldIntegers_isDiscreteValuationRing F (elementAlgebra S.b)
    let := subfieldIntegers_isDiscreteValuationRing F (elementAlgebra T.b)
    let C := S.chain.subfieldChain (elementAlgebra S.b) hs.1.1.snd
    let D := T.chain.subfieldChain (elementAlgebra T.b) ht.1.1.snd
    let k := ResidueField (subfieldIntegers F (elementAlgebra S.b))
    let k' := ResidueField (subfieldIntegers F (elementAlgebra T.b))
    ∀ {e f : ℕ}, e = C.period →
      ∀ (b : ∀ i : Fin e, Module.Basis (Fin f) k (C.Layer ((i : ℕ) : ℤ)))
        (φ : U[S] →* (Fin e → GeneralLinear f k)),
      IsLayerReduction C U[S] (fun _ hu i _ hv => S.chain.apply_mem_lattice_of_mem_unitFiltration
        hu.2 i hv) b φ →
      e = D.period ∧
      ∃ (γ : k ≃+* k') (s : Fin e ≃ Fin e)
        (b' : ∀ i : Fin e, Module.Basis (Fin f) k' (D.Layer ((i : ℕ) : ℤ)))
        (φ' : U[T] →* (Fin e → GeneralLinear f k')),
        IsLayerReduction D U[T] (fun _ hu i _ hv => T.chain.apply_mem_lattice_of_mem_unitFiltration
          hu.2 i hv) b' φ' ∧
        ∀ (u : U[S]) (u' : U[T]) {y : G}, y ∈ J₁[S,q] →
          (u : G) * y = (u' : G) → ∀ i, φ' u' i = generalLinearMapEquiv γ f (φ u (s i)) := by
  intro instE instE' finE finE' dvrE dvrE' C D k k' e f he b φ hφ
  let E := elementAlgebra S.b
  let E' := elementAlgebra T.b
  let : Field E := instE
  let : Field E' := instE'
  let : FiniteDimensional F E := finE
  let hdomain : IsDomain (subfieldIntegers F E) := (subfieldIntegers F E).isDomain
  let hfrac := subfieldIntegers_isFractionRing F E
  obtain ⟨hper, γ, hγ⟩ := commonCharacter_residueEquiv_on_layers
    ψF hψ S T q q' hr hr' hs ht ho hn hP hθ hθ' hp
  have he' : e = D.period := he.trans hper
  obtain ⟨d, hd⟩ := LatticeChain.exists_indexShift_of_order_eq ho
  have hCD (i : ℤ) (v : V) : v ∈ D.lattice i ↔ v ∈ C.lattice (i + d) := by
    change v ∈ T.chain.lattice i ↔ v ∈ S.chain.lattice (i + d)
    rw [hd i]
  have hscalar (a : subfieldIntegers F E) (a' : subfieldIntegers F E')
      (ha : residue _ a' = γ (residue _ a)) (i : ℤ) (v : V) (hv : v ∈ C.lattice i) :
      a • v - a' • v ∈ C.lattice (i + 1) := by
    have h := hγ a a' ha i v hv
    change (algebraMap (subfieldIntegers F E) E a) • v -
      (algebraMap (subfieldIntegers F E') E' a') • v ∈ S.chain.lattice (i + 1) at h
    change a • v - a' • v ∈ S.chain.lattice (i + 1)
    simpa only [algebraMap_smul] using h
  let rO : CommRing (subfieldIntegers F E) := (subfieldIntegers F E).toCommRing
  let rO' : CommRing (subfieldIntegers F E') := (subfieldIntegers F E').toCommRing
  let aO : Algebra (subfieldIntegers F E) E := (subfieldIntegers F E).toAlgebra
  let aO' : Algebra (subfieldIntegers F E') E' := (subfieldIntegers F E').toAlgebra
  let mE : Module E V := inferInstanceAs (Module (elementAlgebra S.b) V)
  let mE' : Module E' V := inferInstanceAs (Module (elementAlgebra T.b) V)
  let mO : Module (subfieldIntegers F E) V :=
    inferInstanceAs (Module (subfieldIntegers F (elementAlgebra S.b)) V)
  let mO' : Module (subfieldIntegers F E') V :=
    inferInstanceAs (Module (subfieldIntegers F (elementAlgebra T.b)) V)
  let tO : IsScalarTower (subfieldIntegers F E) E V :=
    inferInstanceAs (IsScalarTower (subfieldIntegers F (elementAlgebra S.b)) (elementAlgebra S.b) V)
  let tO' : IsScalarTower (subfieldIntegers F E') E' V :=
    inferInstanceAs (IsScalarTower (subfieldIntegers F (elementAlgebra T.b)) (elementAlgebra T.b) V)
  have hcomparisons := @exists_layerEquivs_of_residueComparison
    (subfieldIntegers F E) E (subfieldIntegers F E') E' V
    rO instE aO rO' instE' aO' inferInstance mE mO tO mE' mO' tO'
    C D hdomain dvrE hfrac dvrE'.toIsLocalRing d hCD e he γ hscalar
  obtain ⟨s, a, hmem, τ, hτ, hmk⟩ := hcomparisons
  let b' := fun i => basisTransport γ (τ i) (hτ i) (b (s i))
  let hU : ∀ u ∈ U[S], ∀ (i : ℤ) (v : V), v ∈ C.lattice i → (u : A) v ∈ C.lattice i :=
    fun _ hu i _ hv => S.chain.apply_mem_lattice_of_mem_unitFiltration hu.2 i hv
  let hU' : ∀ u ∈ U[T], ∀ (i : ℤ) (v : V), v ∈ D.lattice i → (u : A) v ∈ D.lattice i :=
    fun _ hu i _ hv => T.chain.apply_mem_lattice_of_mem_unitFiltration hu.2 i hv
  obtain ⟨r, hLift⟩ := exists_relativeUnitLift T.chain T.b ht.1.1.fst D (fun _ _ => Iff.rfl)
  obtain ⟨φ', hφ'⟩ := exists_layerReduction_of_lift D U[T] hU' r hLift he' b'
  refine ⟨he', γ, s, b', φ', hφ', fun u u' y hy huy i => ?_⟩
  exact layerReduction_eq_of_comparison C D U[S] U[T] hU hU' s a hmem γ τ hτ hmk b φ hφ φ' hφ'
    u u' (fun j v => centralizerUnit_apply_smul hs.1.1.fst u.2.1 (a j) v)
    (sub_apply_mem_next_lattice_of_mul_simpleJOne S T q ho u u' hy huy) i

end Langlands.BushnellKutzko
