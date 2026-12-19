import Langlands.Endoscopy.Weighted.ArithmeticTorusDecomposition
import Langlands.Endoscopy.Weighted.ArithmeticTorusCarry
import Langlands.Endoscopy.Weighted.ArithmeticTorusHelpers
import Langlands.Geometry.Building.Kottwitz.CompositumUniformizer
import Langlands.Endoscopy.Weighted.ArithmeticTorusValue
import Langlands.Endoscopy.Weighted.ArithmeticTorusReduction

/-! # The corrected representative of the explicit torus cocycle -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
namespace ArithmeticComparison

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.MonoidalCategory TensorProduct
open ValuativeRel LocalGalois.Separable Geometry.Building Geometry.Building.Kottwitz
open LocalDuality StableOrbit TwistedConjugacy Ngo.Counting Representation
open ClassFieldTheory.Local TorusPointsTensorGalois ArithmeticTorusCochain GaloisCohomology.Local

universe u
set_option backward.isDefEq.respectTransparency false

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "Ω" => SeparableClosure F

section Generic

variable (E L : Type u) [Field E] [Field L] [Algebra F E] [Algebra F L] [Algebra E L]
  [IsScalarTower F E L] [Algebra E (SeparableClosure F)] [Algebra L (SeparableClosure F)]
  [IsScalarTower F E (SeparableClosure F)] [IsScalarTower F L (SeparableClosure F)]
  [IsScalarTower E L (SeparableClosure F)]

omit [Algebra F E] [Algebra E L] [IsScalarTower F E L] [Algebra E (SeparableClosure F)]
  [IsScalarTower F E (SeparableClosure F)] [IsScalarTower E L (SeparableClosure F)] in
/-- The spectral valuation of a unit of `L` is unchanged by the Galois action. -/
theorem sepClosureValuation_unitsGaloisRep [Normal F L] (h : Gal(L/F)) (v : Additive Lˣ) :
    sepClosureValuation F (algebraMap L Ω ((unitsGaloisRep F L h v).toMul : L)) =
      sepClosureValuation F (algebraMap L Ω (v.toMul : L)) := by
  rw [unitsGaloisRep_apply, toMul_ofMul]
  change sepClosureValuation F (algebraMap L Ω (h (v.toMul : L))) = _
  rw [← AlgEquiv.liftNormal_commutes h Ω]
  exact CompositumUniformizer.sepClosureValuation_map F (h.liftNormal Ω) _

omit [Algebra F E] [Algebra E L] [IsScalarTower F E L] [Algebra E (SeparableClosure F)]
  [IsScalarTower F E (SeparableClosure F)] [IsScalarTower E L (SeparableClosure F)] in
/-- If the Frobenius-twisted traces of a family of units of `L` all equal a base unit, then the
product of the family has the spectral valuation of that base unit. -/
theorem sepClosureValuation_prod_of_trace [Normal F L] {G : Type u} [Group G] [Fintype G]
    (ρ : Gal(L/F) →* G) (Q : G → Additive Lˣ) (φ : Gal(L/F)) {n : ℕ} (hn : n ≠ 0)
    (hG : Fintype.card G = n) (π : Fˣ)
    (hQ : ∀ r, ∑ i ∈ Finset.range n, unitsGaloisRep F L (φ ^ i) (Q ((ρ (φ ^ i))⁻¹ * r)) =
      Additive.ofMul (Units.map (algebraMap F L).toMonoidHom π)) :
    sepClosureValuation F (algebraMap L Ω ((∏ r, (Q r).toMul : Lˣ) : L)) =
      sepClosureValuation F (algebraMap F Ω (π : F)) := by
  classical
  let W : Lˣ →* NNReal := (sepClosureValuation F).toMonoidWithZeroHom.toMonoidHom.comp
    ((algebraMap L Ω).toMonoidHom.comp (Units.coeHom L))
  have hW : ∀ v : Additive Lˣ, W v.toMul = sepClosureValuation F (algebraMap L Ω (v.toMul : L)) :=
    fun _ => rfl
  have hsum : ∑ i ∈ Finset.range n, unitsGaloisRep F L (φ ^ i) (∑ r, Q r) =
      n • Additive.ofMul (Units.map (algebraMap F L).toMonoidHom π) := by
    calc ∑ i ∈ Finset.range n, unitsGaloisRep F L (φ ^ i) (∑ r, Q r)
        = ∑ i ∈ Finset.range n, ∑ r, unitsGaloisRep F L (φ ^ i) (Q ((ρ (φ ^ i))⁻¹ * r)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum]
          exact (Fintype.sum_equiv (Equiv.mulLeft (ρ (φ ^ i))⁻¹)
            (fun r => unitsGaloisRep F L (φ ^ i) (Q ((ρ (φ ^ i))⁻¹ * r))) _
            fun _ => rfl).symm
      _ = ∑ r, ∑ i ∈ Finset.range n, unitsGaloisRep F L (φ ^ i) (Q ((ρ (φ ^ i))⁻¹ * r)) :=
          Finset.sum_comm
      _ = n • Additive.ofMul (Units.map (algebraMap F L).toMonoidHom π) := by
          simp only [hQ, Finset.sum_const, Finset.card_univ, hG]
  have h₁ : W (∑ i ∈ Finset.range n, unitsGaloisRep F L (φ ^ i) (∑ r, Q r)).toMul =
      W (∑ r, Q r).toMul ^ n := by
    rw [toMul_sum, map_prod, Finset.prod_congr rfl fun i _ => (show
      W (unitsGaloisRep F L (φ ^ i) (∑ r, Q r)).toMul = W (∑ r, Q r).toMul by
        rw [hW, hW, sepClosureValuation_unitsGaloisRep]), Finset.prod_const, Finset.card_range]
  have h₂ : W (n • Additive.ofMul (Units.map (algebraMap F L).toMonoidHom π)).toMul =
      sepClosureValuation F (algebraMap F Ω (π : F)) ^ n := by
    rw [toMul_nsmul, map_pow, toMul_ofMul]
    congr 1
    change sepClosureValuation F (algebraMap L Ω (algebraMap F L (π : F))) = _
    rw [← IsScalarTower.algebraMap_apply]
  rw [hsum, h₂] at h₁
  rw [← toMul_sum, ← hW]
  exact ((pow_left_inj₀ zero_le zero_le hn).1 h₁).symm

omit [Algebra F E] [Algebra E L] [IsScalarTower F E L] [Algebra E (SeparableClosure F)]
  [IsScalarTower F E (SeparableClosure F)] [IsScalarTower E L (SeparableClosure F)]
  [Algebra F L] [Algebra L (SeparableClosure F)] [IsScalarTower F L (SeparableClosure F)] in
/-- Separable inertia restricts trivially to a finite unramified stage. -/
theorem restrictNormal_inertia (U : IntermediateField F Ω) [FiniteDimensional F U] [Normal F U]
    (hU : ArithmeticUnramified F U) (i : separableInertia F) : i.val.restrictNormal U = 1 := by
  refine AlgEquiv.ext fun v => ?_
  apply (algebraMap U Ω).injective
  rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.one_apply]
  have hv : (v : Ω) ∈ inertiaFixedField F := unramified_le F U hU v.2
  exact (IntermediateField.mem_fixedField_iff _ _).1 hv i.val i.2

variable [FiniteDimensional F E] [IsGalois F E] [FiniteDimensional F L] [IsGalois F L]
  [Fintype Gal(E/F)]
  (U : IntermediateField F (SeparableClosure F)) [FiniteDimensional F U] [IsGalois F U]
  [Algebra U L] [IsScalarTower F U L] [IsScalarTower U L (SeparableClosure F)]

/-- Over a compositum `L` of `E` with an unramified extension `U` of the same degree, the
explicit cocycle is cohomologous to the extension of the point of the corrected permutation
cochain `Q`: the coboundary is trivial on inertia, `Q` is inertia equivariant and, at an
arithmetic Frobenius, the product of `Q` has the valuation of a uniformizer. -/
theorem exists_corrected_representative [NeZero (Module.finrank F U)]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left]
    (hL : IsSplitTorus (baseChanged F L T).toGrp)
    (hU : ArithmeticUnramified F U) (hdeg : Module.finrank F U = Module.finrank F E)
    (hinj : ∀ m : Gal(L/F), AlgEquiv.restrictNormalHom E m = 1 →
      AlgEquiv.restrictNormalHom U m = 1 → m = 1)
    (a : groupCohomology.cocycles₂ (unitsRepresentation F E))
    (ha : IsFiniteFundamentalClass F E Ω (groupCohomology.H2π _ a))
    (x : cocharacterLattice (baseChanged F E T))
    (hx : ∑ r : Gal(E/F), cocharacterLattice.galoisRepresentation F E T r x = 0)
    (z : Cocycle Gal(Ω/F) (affinePoints T.toGrp (CommAlgCat.of F Ω)))
    (hz : ∀ σ : Gal(Ω/F), z.val σ = GaloisPoint.relativeExtend F E Ω T.toGrp
      (coefficientEvaluation F E T (Tate.normZeroCochain (unitsRepresentation F E)
        (latticeRepresentation F E T) a x (σ.restrictNormal E))).toMul)
    (Fr : Gal(Ω/F)) :
    ∃ b, (∀ i : separableInertia F, z.val i.val = b * (i.val • b)⁻¹) ∧
      ∃ Q : Gal(E/F) → Additive Lˣ,
        b⁻¹ * z.val Fr * (Fr • b) =
          GaloisPoint.relativeExtend F L Ω T.toGrp (permutationPoint F E L T x Q) ∧
        (∀ i : separableInertia F, ∀ r, Q (i.val.restrictNormal E * r) =
          Additive.ofMul (Units.map (i.val.restrictNormal L).toMonoidHom (Q r).toMul)) ∧
        (LocalGalois.SepClosed.absoluteResidueHom F Ω Fr = Galois.FiniteField.arithmeticFrobenius 𝓀[F] →
          1 < Module.finrank F E →
          sepClosureValuation F (algebraMap L Ω ((∏ r, (Q r).toMul : Lˣ) : L)) =
            sepClosureValuation F (algebraMap F Ω (localUniformizer F : F))) := by
  classical
  obtain ⟨β₀, hβ⟩ := ArithmeticTorusCarry.exists_carry_correction F E L U hU hdeg a ha
    (localUniformizer F) (normalizedUnitOrder_localUniformizer F)
  let β : Gal(L/F) → Additive Lˣ := β₀
  let ρ : Gal(L/F) →* Gal(E/F) := AlgEquiv.restrictNormalHom E
  let χ : Gal(L/F) →* Multiplicative (ZMod (Module.finrank F U)) :=
    (finiteUnramifiedCyclicCoordinate F U hU).toMonoidHom.comp (AlgEquiv.restrictNormalHom U)
  let a' := inflatedCochain F E L a
  let π₀ : Additive Lˣ := Additive.ofMul (Units.map (algebraMap F L).toMonoidHom
    (localUniformizer F))
  have hρ : Function.Surjective ρ := AlgEquiv.restrictNormalHom_surjective L
  have ha' : ∀ h₁ h₂ h₃ : Gal(L/F), unitsGaloisRep F L h₁ (a' (ρ h₂) (ρ h₃)) -
      a' (ρ (h₁ * h₂)) (ρ h₃) + a' (ρ h₁) (ρ (h₂ * h₃)) - a' (ρ h₁) (ρ h₂) = 0 :=
    inflatedCochain_cocycle F E L a
  have hβ' : ∀ h₁ h₂ : Gal(L/F), a' (ρ h₁) (ρ h₂) -
      cyclicCarry (χ h₁).toAdd (χ h₂).toAdd • π₀ =
      unitsGaloisRep F L h₁ (β h₂) - β (h₁ * h₂) + β h₁ := by
    intro h₁ h₂
    rw [unitsGaloisRep_apply, ← unitsRepresentation_ρ_eq_map F L]
    exact hβ h₁ h₂
  have hU' : ∀ m : Gal(L/F), χ m = 1 → AlgEquiv.restrictNormalHom U m = 1 := fun m hm =>
    (finiteUnramifiedCyclicCoordinate F U hU).injective (hm.trans (map_one _).symm)
  have hinj' : ∀ m₁ m₂ : Gal(L/F), χ m₁ = 1 → χ m₂ = 1 → ρ m₁ = ρ m₂ → m₁ = m₂ := by
    intro m₁ m₂ h₁ h₂ h₃
    rw [← inv_mul_eq_one]
    apply hinj
    · change ρ (m₁⁻¹ * m₂) = 1
      rw [map_mul, map_inv, h₃, inv_mul_cancel]
    · rw [map_mul, map_inv, hU' _ h₁, hU' _ h₂, inv_one, one_mul]
  have hu₀ : ¬IsOfFinOrder (Units.map (algebraMap F E).toMonoidHom (localUniformizer F)) := by
    intro hfin
    obtain ⟨k, hk, hpow⟩ := hfin.exists_pow_eq_one
    have h₁ : localUniformizer F ^ k = 1 := by
      apply Units.ext
      apply (algebraMap F E).injective
      have := congrArg (fun w : Eˣ => (w : E)) hpow
      simpa using this
    have h₂ := congrArg (fun w : Fˣ => normalizedUnitOrder F (Additive.ofMul w)) h₁
    simp only [ofMul_pow, map_nsmul, normalizedUnitOrder_localUniformizer, ofMul_one,
      map_zero] at h₂
    simp at h₂
    omega
  have hχi : ∀ i : separableInertia F, χ (i.val.restrictNormal L) = 1 := by
    intro i
    change finiteUnramifiedCyclicCoordinate F U hU
      ((i.val.restrictNormal L).restrictNormal U) = 1
    rw [restrictNormal_tower F U L Ω, restrictNormal_inertia F U hU i, map_one]
  have hρi : ∀ i : separableInertia F, ρ (i.val.restrictNormal L) = i.val.restrictNormal E :=
    fun i => restrictNormal_tower F E L Ω i.val
  let B := GaloisPoint.relativeExtend F L Ω T.toGrp
    (permutationPoint F E L T x (corr ρ χ a' β))
  have hdec : ∀ σ : Gal(Ω/F), z.val σ = GaloisPoint.relativeExtend F L Ω T.toGrp
      (permutationPoint F E L T x (corrected (unitsGaloisRep F L) ρ χ a' β
        (σ.restrictNormal L))) * GaloisPoint.conjugate F Ω T.toGrp σ B * B⁻¹ := fun σ => by
    rw [hz σ]
    exact relativeExtend_normZeroCochain_decomp F E L Ω T x hL hu₀ hx χ a β σ
  refine ⟨B⁻¹, fun i => ?_, corrected (unitsGaloisRep F L) ρ χ a' β (Fr.restrictNormal L),
    ?_, fun i r => ?_, fun hFr hn => ?_⟩
  · have hzero : corrected (unitsGaloisRep F L) ρ χ a' β (i.val.restrictNormal L) = 0 := by
      funext r
      exact corrected_ker (π₀ := π₀) hρ ha' hβ' hinj' (hχi i) r
    rw [hdec, hzero, permutationPoint_zero, map_one, one_mul]
    change _ = B⁻¹ * (GaloisPoint.conjugate F Ω T.toGrp i.val B⁻¹)⁻¹
    rw [map_inv, inv_inv, mul_comm]
  · rw [hdec]
    change B⁻¹⁻¹ * _ * GaloisPoint.conjugate F Ω T.toGrp Fr B⁻¹ = _
    rw [map_inv, inv_inv, mul_inv_eq_iff_eq_mul, mul_comm B, mul_assoc, inv_mul_cancel, mul_one]
  · have h := corrected_inv (π₀ := π₀) hρ ha' hβ' hinj' (hχi i) (Fr.restrictNormal L)
      (ρ (i.val.restrictNormal L) * r)
    rw [inv_mul_cancel_left, hρi] at h
    exact h.symm
  · have hnU : 2 ≤ Module.finrank F U := hdeg ▸ hn
    have hφ : χ (Fr.restrictNormal L) = Multiplicative.ofAdd 1 := by
      change finiteUnramifiedCyclicCoordinate F U hU ((Fr.restrictNormal L).restrictNormal U) = _
      rw [restrictNormal_tower F U L Ω, restrict_frobenius F U hU Fr hFr,
        ← cyclicCoordinateGenerator_finiteUnramified F U hU, cyclicCoordinateGenerator,
        MulEquiv.apply_symm_apply]
    refine sepClosureValuation_prod_of_trace F L ρ _ (Fr.restrictNormal L)
      (n := Module.finrank F U) (by omega) ?_ (localUniformizer F) fun r => ?_
    · rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, hdeg]
    · exact corrected_norm hρ ha' hβ' hinj' hφ hnU r

end Generic

section Compositum

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An automorphism of `Ω` restricting trivially to a normal intermediate field fixes it. -/
theorem mem_fixingSubgroup_of_restrictNormal (W : IntermediateField F Ω) [Normal F W]
    (σ : Gal(Ω/F)) (h : σ.restrictNormal W = 1) : σ ∈ W.fixingSubgroup := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun w hw => ?_
  have e := AlgEquiv.restrictNormal_commutes σ W ⟨w, hw⟩
  rw [h, AlgEquiv.one_apply] at e
  exact e.symm

set_option maxHeartbeats 1600000 in
/-- The explicit norm-zero cocycle of a cup-normalized class over a finite Galois splitting
field of degree at least two has a representative that is trivial on inertia and whose value at
an arithmetic Frobenius lift is unramified with Kottwitz value the class of the cocharacter. -/
theorem explicit_representative (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (Fr : Gal(Ω/F))
    (hFr : LocalGalois.SepClosed.absoluteResidueHom F Ω Fr =
      Galois.FiniteField.arithmeticFrobenius 𝓀[F])
    (E : IntermediateField F Ω) [FiniteDimensional F E] [IsGalois F E] [Fintype Gal(E/F)]
    (hE : IsSplitTorus (baseChanged F E T).toGrp) (hn : 1 < Module.finrank F E)
    (a : groupCohomology.cocycles₂ (unitsRepresentation F E))
    (ha : IsFiniteFundamentalClass F E Ω (groupCohomology.H2π _ a))
    (x : cocharacterLattice (baseChanged F E T))
    (hx : (∑ g : Gal(E/F), torusAction F E T g x) = 0)
    (z : Cocycle Gal(Ω/F) (affinePoints T.toGrp (CommAlgCat.of F Ω)))
    (hz : ∀ σ : Gal(Ω/F), z.val σ = GaloisPoint.relativeExtend F E Ω T.toGrp
      (coefficientEvaluation F E T (Tate.normZeroCochain (unitsRepresentation F E)
        (latticeRepresentation F E T) a x (σ.restrictNormal E))).toMul) :
    ∃ b, (∀ i : separableInertia F, z.val i.val = b * (i.val • b)⁻¹) ∧
      ∃ t y, HasUnramifiedValue F T hT Fr z b t y ∧
        Coinvariants.mk (torusAction F Ω T) y =
          Coinvariants.mk (torusAction F Ω T) (cocharacterLattice.towerExtension F E Ω T x) := by
  classical
  obtain ⟨U, hUfin, hUgal, hU, hdeg⟩ :=
    exists_finiteUnramified_finrank F (Module.finrank F E) (by omega)
  have hLfin : FiniteDimensional F (E ⊔ U : IntermediateField F Ω) := inferInstance
  have hLgal : IsGalois F (E ⊔ U : IntermediateField F Ω) := inferInstance
  have hfixL : (E ⊔ U).fixingSubgroup = E.fixingSubgroup ⊓ U.fixingSubgroup :=
    IntermediateField.fixingSubgroup_sup
  have hEL : E ≤ E ⊔ U := le_sup_left
  have hUL : U ≤ E ⊔ U := le_sup_right
  have hLle : E ⊔ U ≤ inertiaFixedField F ⊔ E :=
    sup_le le_sup_right (le_sup_of_le_left (unramified_le F U hU))
  generalize E ⊔ U = L at hLfin hLgal hfixL hEL hUL hLle
  let : Algebra E L := (IntermediateField.inclusion hEL).toAlgebra
  let : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower E L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Algebra U L := (IntermediateField.inclusion hUL).toAlgebra
  let : IsScalarTower F U L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower U L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsAffine T.X.left := torusIsAffine F T hT
  have : NeZero (Module.finrank F U) := ⟨by omega⟩
  have hL : IsSplitTorus (baseChanged F L T).toGrp := hE.baseChange_fieldTower F E L T.toGrp
  have hinj : ∀ m : Gal(L/F), AlgEquiv.restrictNormalHom E m = 1 →
      AlgEquiv.restrictNormalHom U m = 1 → m = 1 := by
    intro m hmE hmU
    have hσ : m.liftNormal Ω ∈ L.fixingSubgroup := by
      rw [hfixL]
      refine ⟨mem_fixingSubgroup_of_restrictNormal F E _ ?_,
        mem_fixingSubgroup_of_restrictNormal F U _ ?_⟩
      · rw [← restrictNormal_tower F E L Ω, AlgEquiv.restrict_liftNormal]
        exact hmE
      · rw [← restrictNormal_tower F U L Ω, AlgEquiv.restrict_liftNormal]
        exact hmU
    refine AlgEquiv.ext fun l => ?_
    apply (algebraMap L Ω).injective
    rw [AlgEquiv.one_apply, ← AlgEquiv.liftNormal_commutes m Ω l]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ l l.2
  obtain ⟨b, hb, Q, hQv, hQ, hval⟩ :=
    exists_corrected_representative F E L U T hL hU hdeg hinj a ha x hx z hz Fr
  refine ⟨b, hb, ?_⟩
  obtain ⟨t, ht, y, hy, hmk⟩ := frobenius_value F E L hEL hLle T hT hE x Q hQ
    (localUniformizer F) (normalizedUnitOrder_localUniformizer F) (hval hFr hn)
  exact ⟨t, y, ⟨ht.trans hQv.symm, hy⟩, hmk⟩

end Compositum

/-- **Arithmetic torus class.** -/
theorem arithmeticTorusClass : ArithmeticTorusClassStatement.{u} :=
  reduce fun F _ _ _ _ T hT Fr hFr E _ _ _ hE hn a ha x hx z hz =>
    explicit_representative F T hT Fr hFr E hE hn a ha x hx z hz

end ArithmeticComparison
end Langlands.Endoscopy.Weighted
