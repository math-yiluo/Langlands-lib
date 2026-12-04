import Langlands.Covering.KazhdanPatterson.KPOpenIntegralSplitting
import Langlands.Covering.KazhdanPatterson.TameIntegralNormalization
import Langlands.Covering.KazhdanPatterson.KPLocalIntegralSplittingStatement
import Langlands.Covering.BrylinskiDeligne.LocalTorusCoverTame
import Langlands.GaloisCohomology.Local.Arithmetic.Units
import Langlands.KTheory.HilbertNormResidueLocalLawsProof
import Langlands.Representation.Plancherel.LocalFieldUnits
import Langlands.Group.GL.UpperTriangularMaximalSolvable
import Langlands.Group.GL.SingletonBlocks
import Langlands.Covering.KazhdanPatterson.DeterminantInsertion
import Langlands.Covering.KazhdanPatterson.DeterminantBruhatFactors

/-! # Open and canonical integral splittings of the Kazhdan–Patterson cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL)
open GeneralLinear (monomialRepresentative monomialRepresentative_entry)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

section IntegralUnits

variable {F : Type*} [Field F] {m : ℕ}

/-- The inclusion of the invertible matrices over a subring. -/
abbrev integralUnitsMap (O : Subring F) : GL (Fin m) O →* GL (Fin m) F :=
  Units.map ((O.subtype.mapMatrix : Matrix (Fin m) (Fin m) O →+* Matrix (Fin m) (Fin m) F)).toMonoidHom

theorem integralUnitsMap_mem (O : Subring F) (G : GL (Fin m) O) :
    integralUnitsMap O G ∈ GeneralLinearGroup.integralSubgroup (Fin m) O := by
  rw [GeneralLinearGroup.mem_integralSubgroup]
  refine ⟨fun i j => ((G : Matrix (Fin m) (Fin m) O) i j).property, fun i j => ?_⟩
  rw [← map_inv]
  exact (((G⁻¹ : GL (Fin m) O) : Matrix (Fin m) (Fin m) O) i j).property

/-- An invertible matrix whose entries and inverse entries lie in a subring is invertible over
the subring. -/
theorem exists_integralUnitsMap_eq (O : Subring F) {g : GL (Fin m) F}
    (hg : g ∈ GeneralLinearGroup.integralSubgroup (Fin m) O) :
    ∃ G : GL (Fin m) O, integralUnitsMap O G = g := by
  obtain ⟨hg₁, hg₂⟩ := (GeneralLinearGroup.mem_integralSubgroup _ _ _).mp hg
  have hinj : Function.Injective
      (O.subtype.mapMatrix : Matrix (Fin m) (Fin m) O →+* Matrix (Fin m) (Fin m) F) :=
    fun _ _ h => Matrix.map_injective Subtype.val_injective h
  let A : Matrix (Fin m) (Fin m) O := Matrix.of fun i j => ⟨g i j, hg₁ i j⟩
  let B : Matrix (Fin m) (Fin m) O := Matrix.of fun i j => ⟨g⁻¹ i j, hg₂ i j⟩
  have hA : O.subtype.mapMatrix A = (g : Matrix (Fin m) (Fin m) F) := by
    ext i j
    rfl
  have hB : O.subtype.mapMatrix B = ((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) := by
    ext i j
    rfl
  exact ⟨{ val := A
           inv := B
           val_inv := hinj (by rw [map_mul, map_one, hA, hB]; exact g.val_inv)
           inv_val := hinj (by rw [map_mul, map_one, hA, hB]; exact g.inv_val) },
    Units.ext rfl⟩

theorem integralUnitsMap_diagUnit (O : Subring F) (d : Fin m → Oˣ) :
    integralUnitsMap O (Geometry.Building.GeneralLinearParahoric.diagUnit d) =
      diagonalUnits fun i => Units.map O.subtype.toMonoidHom (d i) := by
  apply Units.ext
  rw [GeneralLinear.Iwasawa.diagonalUnits_val]
  change O.subtype.mapMatrix (Matrix.diagonal fun k => (d k : O)) = _
  rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
  rfl

theorem integralUnitsMap_transvectionUnit (O : Subring F) {i j : Fin m} (hij : i ≠ j) (x : O) :
    integralUnitsMap O (Geometry.Building.GeneralLinearParahoric.transvectionUnit hij x) =
      GeneralLinear.transvectionUnit i j hij (x : F) := by
  apply Units.ext
  change O.subtype.mapMatrix (Matrix.transvection i j x) = Matrix.transvection i j (x : F)
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

theorem permutation_mem_integralSubgroup (O : Subring F) (w : Equiv.Perm (Fin m)) :
    GeneralLinear.permutation m F w ∈ GeneralLinearGroup.integralSubgroup (Fin m) O := by
  rw [GeneralLinearGroup.mem_integralSubgroup]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [GeneralLinear.permutation_entry]
    split_ifs
    exacts [O.one_mem, O.zero_mem]
  · rw [← map_inv, GeneralLinear.permutation_entry]
    split_ifs
    exacts [O.one_mem, O.zero_mem]

theorem transvectionUnit_mem_upperUnipotent' {i j : Fin m} (hij : i < j) (c : F) :
    GeneralLinear.transvectionUnit i j hij.ne c ∈ GeneralLinear.upperUnipotent m F := by
  refine ⟨fun a b hba => ?_, fun a => ?_⟩
  · have hba' : b < a := hba
    change Matrix.transvection i j c a b = 0
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hba'.ne', Matrix.single_apply_of_ne,
      add_zero]
    rintro ⟨rfl, rfl⟩
    exact lt_asymm hij hba
  · change Matrix.transvection i j c a a = 1
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply_of_ne,
      add_zero]
    rintro ⟨rfl, h⟩
    exact hij.ne h.symm

/-- An upper unitriangular matrix has determinant one. -/
theorem determinant_eq_one_of_mem_upperUnipotent {g : GeneralLinear m F}
    (hg : g ∈ GeneralLinear.upperUnipotent m F) : GeneralLinear.determinant g = 1 := by
  obtain ⟨hlow, hdiag⟩ := (GeneralLinear.mem_upperUnipotent_iff (n := m) (R := F) g).mp hg
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one,
    Matrix.det_of_isUpperTriangular (fun i j h => hlow i j h)]
  simp [hdiag]

end IntegralUnits

section Monomial

variable {F : Type*} [Field F] {r : ℕ}

/-- The extension of a permutation of `Fin r` to `Fin (r + 1)` fixing the last index. -/
def permSnoc (w : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r + 1)) :=
  finSuccEquivLast.trans ((Equiv.optionCongr w).trans finSuccEquivLast.symm)

theorem permSnoc_castSucc (w : Equiv.Perm (Fin r)) (i : Fin r) :
    permSnoc w i.castSucc = (w i).castSucc := by
  simp [permSnoc, finSuccEquivLast_castSucc, finSuccEquivLast_symm_some]

theorem permSnoc_last (w : Equiv.Perm (Fin r)) : permSnoc w (Fin.last r) = Fin.last r := by
  simp [permSnoc, finSuccEquivLast_last]

/-- The determinant embedding of a monomial matrix is monomial. -/
theorem toGL_determinantEmbedding_monomialRepresentative (w : Equiv.Perm (Fin r))
    (d : Fin r → Fˣ) :
    toGL (determinantEmbedding (monomialRepresentative w d)) =
      monomialRepresentative (permSnoc w)
        (Fin.snoc d (GeneralLinear.determinant (monomialRepresentative w d))⁻¹ :
          Fin (r + 1) → Fˣ) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [monomialRepresentative_entry]
  change determinantEmbedding (monomialRepresentative w d) i j = _
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rw [determinantEmbedding_last, permSnoc_last, ite_eq_left rfl, Fin.snoc_last]
    | cast j =>
      rw [(determinantEmbedding_cross _ j).2, permSnoc_castSucc,
        ite_eq_right (Fin.castSucc_ne_last _)]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [(determinantEmbedding_cross _ i).1, permSnoc_last,
        ite_eq_right (Fin.castSucc_ne_last i).symm]
    | cast j =>
      rw [determinantEmbedding_castSucc, monomialRepresentative_entry, permSnoc_castSucc]
      simp only [Fin.castSucc_inj, Fin.snoc_castSucc]

theorem isSpecialLinearMonomial_determinantEmbedding (w : Equiv.Perm (Fin r))
    (d : Fin r → Fˣ) :
    IsSpecialLinearMonomial (determinantEmbedding (monomialRepresentative w d)) :=
  ⟨_, _, toGL_determinantEmbedding_monomialRepresentative w d⟩

theorem diagonalUnits_eq_monomialRepresentative (t : Fin r → Fˣ) :
    diagonalUnits t = monomialRepresentative 1 t := by
  rw [monomialRepresentative, map_one, one_mul]

theorem permutation_eq_monomialRepresentative (w : Equiv.Perm (Fin r)) :
    GeneralLinear.permutation r F w = monomialRepresentative w 1 := by
  rw [monomialRepresentative, map_one, mul_one]

end Monomial

section Tame

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

open ValuativeRel

set_option quotPrecheck false in
local notation "𝒪" => (ValuativeRel.valuation F).integer

/-- If `n` is invertible in the residue field, every principal unit is an `n`-th power. -/
theorem mem_powers_of_principalLevel_one {n : ℕ} (htame : (n : 𝓀[F]) ≠ 0) {u : Fˣ}
    (hu : u ∈ (𝒪).toSubmonoid.units) (hu1 : (u : F) - 1 ∈ principalLevelIdeal F 1) :
    u ∈ (powMonoidHom (α := Fˣ) n).range := by
  let w : 𝒪[F]ˣ := ⟨⟨u, hu.1⟩, ⟨((u⁻¹ : Fˣ) : F), hu.2⟩, Subtype.ext (Units.mul_inv u),
    Subtype.ext (Units.inv_mul u)⟩
  have hw : w ∈ GaloisCohomology.Local.unitFiltration F 1 := by
    rw [GaloisCohomology.Local.mem_unitFiltration]
    obtain ⟨y, hy, hyu⟩ := mem_principalLevelIdeal.mp hu1
    have hwy : (w : 𝒪[F]) - 1 = y := by
      apply Subtype.ext
      rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one]
      exact hyu.symm
    rw [hwy]
    exact hy
  obtain ⟨x, -, hx⟩ := GaloisCohomology.Local.exists_pow_eq_of_mem_unitFiltration_one htame hw
  refine ⟨Units.map (𝒪).subtype.toMonoidHom x, ?_⟩
  apply Units.ext
  rw [powMonoidHom_apply, ← map_pow, hx]
  rfl

/-- Integral units have order zero. -/
theorem mem_orderHom_ker_of_mem_units {a : Fˣ} (ha : a ∈ (𝒪).toSubmonoid.units) :
    a ∈ (Covering.BrylinskiDeligne.LocalTorusCover.orderHom F).ker := by
  let v := valuation F
  have h1 : v (a : F) ≤ 1 := ha.1
  have hai : v ((a⁻¹ : Fˣ) : F) ≤ 1 := ha.2
  rw [Units.val_inv_eq_inv_val, map_inv₀] at hai
  have hp : 0 < v (a : F) := pos_iff_ne_zero.mpr ((map_ne_zero v).mpr a.ne_zero)
  rw [Covering.BrylinskiDeligne.LocalTorusCover.mem_ker_orderHom,
    ClassFieldTheory.Local.normalizedUnitOrder_eq_zero_iff]
  exact le_antisymm h1 ((inv_le_one₀ hp).mp hai)

/-- The source's tame condition `|n| = 1` means that `n` is invertible in the residue field. -/
theorem tame_of_residueNormalizedAbsoluteValue_eq_one {n : ℕ} (hn : (n : F) ≠ 0)
    (h : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1) : (n : 𝓀[F]) ≠ 0 := by
  let a := Units.mk0 (n : F) hn
  have ha : Langlands.Plancherel.fieldNormUnits F a = 1 := by
    apply Units.ext
    apply NNReal.eq
    exact (Langlands.Plancherel.fieldNormUnits_val F a).trans h
  have hU : a ∈ FML.unitGroup F := by
    rw [← Langlands.Plancherel.fieldNormUnits_ker F, MonoidHom.mem_ker]
    exact ha
  have hv : valuation F ((n : 𝒪[F]) : F) = 1 :=
    (Valuation.mem_unitGroup_iff F (valuation F) a).mp hU
  have hu : IsUnit (n : 𝒪[F]) := (Valuation.integer.integers (valuation F)).isUnit_of_one' hv
  have hr := hu.map (IsLocalRing.residue 𝒪[F])
  rw [map_natCast] at hr
  exact hr.ne_zero

variable {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)

include hH in
/-- In tame degree the Hilbert symbol and its inverse are trivial on two integral units. -/
theorem pairing_eq_one_of_mem_units (htame : (n : 𝓀[F]) ≠ 0) {a b : Fˣ}
    (ha : a ∈ (𝒪).toSubmonoid.units) (hb : b ∈ (𝒪).toSubmonoid.units) : H a b = 1 := by
  have h : KTheory.hilbertNormResidue hζ a b = 1 :=
    Covering.BrylinskiDeligne.LocalTorusCover.hilbertNormResidue_eq_one_of_mem_ker hζ htame
      (mem_orderHom_ker_of_mem_units ha) (mem_orderHom_ker_of_mem_units hb)
  rcases hH with rfl | rfl
  · exact h
  · rw [MonoidHom.inv_apply, MonoidHom.inv_apply]
    exact inv_eq_one.mpr h

include hH in
/-- The inverse of the Hilbert symbol, or of its inverse, is skew-symmetric. -/
theorem inv_pairing_skew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
  have h := KTheory.hilbertNormResidue_mul_swap hζ x y
  rcases hH with rfl | rfl
  · rw [MonoidHom.inv_apply, MonoidHom.inv_apply, MonoidHom.inv_apply, MonoidHom.inv_apply,
      ← mul_inv, KTheory.hilbertNormResiduePairing_apply, KTheory.hilbertNormResiduePairing_apply,
      h, inv_one]
  · rw [inv_inv]
    exact h

end Tame

section Uniqueness

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)

set_option quotPrecheck false in
local notation "𝒪" => (ValuativeRel.valuation F).integer

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem splitData_eq_of_lift {D D' : LocalSplitData (projection σ)}
    (hB : D.base = D'.base)
    (hL : ∀ k : D.base, D.lift k = D'.lift ⟨k.val, hB ▸ k.property⟩) : D = D' := by
  cases D
  cases D'
  cases hB
  cases MonoidHom.ext hL
  rfl

/-- The canonical splitting of the cover over the upper unitriangular subgroup. -/
abbrev upperUnipotentLift :
    (GeneralLinear.BlockShape.singletons r).unipotentSubgroup F →* σ.Extension :=
  (blockUnipotentSplitting (GeneralLinear.BlockShape.singletons r) n hn (projection σ)
    (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.val

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_singletons_unipotentSubgroup {g : GeneralLinear r F}
    (hg : g ∈ GeneralLinear.upperUnipotent r F) :
    g ∈ (GeneralLinear.BlockShape.singletons r).unipotentSubgroup F := by
  rw [GeneralLinear.BlockShape.singletons_unipotentSubgroup]
  exact hg

/-- A normalized integral splitting agrees with the canonical unipotent splitting on the upper
unitriangular integral matrices. -/
theorem lift_eq_upperUnipotentLift {D : LocalSplitData (projection σ)}
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (k : D.base)
    (hk : k.val ∈ GeneralLinear.upperUnipotent r F) :
    D.lift k = upperUnipotentLift σ hn ⟨k.val, mem_singletons_unipotentSubgroup hk⟩ := by
  obtain ⟨a, ha⟩ : D.lift k ∈ (upperUnipotentLift σ hn).range := hD.2.2.2 k hk
  have hak : a = ⟨k.val, mem_singletons_unipotentSubgroup hk⟩ := by
    apply Subtype.ext
    exact (((blockUnipotentSplitting (GeneralLinear.BlockShape.singletons r) n hn (projection σ)
      (projection_surjective σ) σ.ker_projection_le_center
      (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.property a).symm.trans
        (congrArg (projection σ) ha)).trans (D.projects k)
  rw [← ha, hak]

/-- Kazhdan–Patterson, uniqueness in Proposition 0.1.3: two splittings over the integral group
with the diagonal, permutation and upper unitriangular normalizations coincide. -/
theorem eq_of_isKPNormalizedIntegralSplitData {D D' : LocalSplitData (projection σ)}
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (hD' : IsKPNormalizedIntegralSplitData σ D' hn) :
    D = D' := by
  let K := GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F)
  have hB : D.base = D'.base := OpenSubgroup.toSubgroup_injective (hD.1.trans hD'.1.symm)
  let f₁ : K →* σ.Extension := D.lift.comp (Subgroup.inclusion hD.1.ge)
  let f₂ : K →* σ.Extension := D'.lift.comp (Subgroup.inclusion hD'.1.ge)
  have hdiag (k : K) (hk : ∃ t : Fin r → Fˣ, k.val = diagonalUnits t) : f₁ k = f₂ k :=
    (hD.2.1 (Subgroup.inclusion hD.1.ge k) hk).trans
      (hD'.2.1 (Subgroup.inclusion hD'.1.ge k) hk).symm
  have hperm (k : K) (hk : ∃ w : Equiv.Perm (Fin r), k.val = GeneralLinear.permutation r F w) :
      f₁ k = f₂ k :=
    (hD.2.2.1 (Subgroup.inclusion hD.1.ge k) hk).trans
      (hD'.2.2.1 (Subgroup.inclusion hD'.1.ge k) hk).symm
  have hupper (k : K) (hk : k.val ∈ GeneralLinear.upperUnipotent r F) : f₁ k = f₂ k :=
    (lift_eq_upperUnipotentLift σ hn hD (Subgroup.inclusion hD.1.ge k) hk).trans
      (lift_eq_upperUnipotentLift σ hn hD' (Subgroup.inclusion hD'.1.ge k) hk).symm
  let ι : GL (Fin r) 𝒪 →* K := (integralUnitsMap 𝒪).codRestrict K (integralUnitsMap_mem 𝒪)
  have hιtr {i j : Fin r} (hij : i ≠ j) (x : 𝒪) :
      (ι (Geometry.Building.GeneralLinearParahoric.transvectionUnit hij x)).val =
        GeneralLinear.transvectionUnit i j hij (x : F) :=
    integralUnitsMap_transvectionUnit 𝒪 hij x
  have htop : (MonoidHom.eqLocus f₁ f₂).comap ι = ⊤ := by
    apply Geometry.Building.GeneralLinearParahoric.eq_top_of_diagUnit_transvectionUnit_mem
    · intro d
      exact hdiag _ ⟨_, integralUnitsMap_diagUnit 𝒪 d⟩
    · intro i j hij x
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · apply hupper
        rw [hιtr]
        exact transvectionUnit_mem_upperUnipotent' hlt (x : F)
      · let P : K := ⟨GeneralLinear.permutation r F (Equiv.swap i j),
          permutation_mem_integralSubgroup 𝒪 _⟩
        let T : K := ι (Geometry.Building.GeneralLinearParahoric.transvectionUnit hij.symm x)
        have hP : P ∈ MonoidHom.eqLocus f₁ f₂ := hperm P ⟨_, rfl⟩
        have hT : T ∈ MonoidHom.eqLocus f₁ f₂ := by
          apply hupper
          change (ι (Geometry.Building.GeneralLinearParahoric.transvectionUnit hij.symm x)).val ∈ _
          rw [hιtr]
          exact transvectionUnit_mem_upperUnipotent' hgt (x : F)
        have heq : ι (Geometry.Building.GeneralLinearParahoric.transvectionUnit hij x) =
            P * T * P⁻¹ := by
          apply Subtype.ext
          change (ι (Geometry.Building.GeneralLinearParahoric.transvectionUnit hij x)).val =
            GeneralLinear.permutation r F (Equiv.swap i j) *
              (ι (Geometry.Building.GeneralLinearParahoric.transvectionUnit hij.symm x)).val *
              (GeneralLinear.permutation r F (Equiv.swap i j))⁻¹
          rw [hιtr, hιtr,
            GeneralLinear.UpperTriangularMaximalSolvable.permutation_conjugate_transvection]
          apply Units.ext
          change Matrix.transvection i j (x : F) =
            Matrix.transvection (Equiv.swap i j j) (Equiv.swap i j i) (x : F)
          rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
        change ι (Geometry.Building.GeneralLinearParahoric.transvectionUnit hij x) ∈
          MonoidHom.eqLocus f₁ f₂
        rw [heq]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hP hT) (Subgroup.inv_mem _ hP)
  have hall (k : K) : f₁ k = f₂ k := by
    obtain ⟨G, hG⟩ := exists_integralUnitsMap_eq 𝒪 k.property
    have hmem : G ∈ (MonoidHom.eqLocus f₁ f₂).comap ι := by
      rw [htop]
      exact Subgroup.mem_top G
    have hk : ι G = k := Subtype.ext hG
    rw [← hk]
    exact hmem
  apply splitData_eq_of_lift σ hB
  intro k
  have hkK : k.val ∈ K := by
    change k.val ∈ GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F)
    rw [← hD.1]
    exact k.property
  exact hall ⟨k.val, hkK⟩

/-- A normalized integral splitting, once it exists, is unique. -/
theorem existsUnique_of_exists_isKPNormalizedIntegralSplitData
    (h : ∃ D : LocalSplitData (projection σ), IsKPNormalizedIntegralSplitData σ D hn) :
    ∃! D : LocalSplitData (projection σ), IsKPNormalizedIntegralSplitData σ D hn := by
  obtain ⟨D, hD⟩ := h
  exact ⟨D, hD, fun D' hD' => (eq_of_isKPNormalizedIntegralSplitData σ hn hD hD').symm⟩

end Uniqueness

section Comparison

variable {r : ℕ} {F A : Type u} [Field F] [CommGroup A]

omit [Field F] in
theorem left_mul_inv_sectionMap {G : Type*} [Group G] (τ : CentralTwoCocycle G A)
    (Y : τ.Extension) : (Y * (sectionMap τ Y.right)⁻¹).left = Y.left := by
  have h : Y * (sectionMap τ Y.right)⁻¹ = inl τ Y.left := by
    rw [mul_inv_eq_iff_eq_mul]
    exact (NormalizedTwoCocycle.Extension.inl_mul_sectionMap τ Y).symm
  rw [h]
  rfl

variable (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ρ : (typeASteinbergProjection r F).ker →* A) (n : ℕ) (hn : (n : F) ≠ 0)
  (hA : ∀ a : A, a ^ n = 1) (H : Fˣ →* Fˣ →* A) (c : ℤ)

/-- The coefficient coordinate of the comparison equivalence `steinbergKPCocycle_equiv`: it
multiplies by the coefficient of the normalized Bruhat lift of the determinant embedding. -/
theorem steinbergKPCocycle_equiv_left
    (x : (steinbergKPCocycle (r := r) (F := F) (A := A) hc ρ n hn hA H c).Extension) :
    (steinbergKPCocycle_equiv hc ρ n hn hA H c x).left =
      x.left * ((powerBruhatLiftData n
        (projection_surjective (steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ)) hn
        (steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ).ker_projection_le_center
        ((steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ).ker_projection_pow n hA)).sectionMap
          (determinantEmbedding x.right)).left := by
  let σP := steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ
  let L := powerBruhatLiftData n (projection_surjective σP) hn σP.ker_projection_le_center
    (σP.ker_projection_pow n hA)
  let Y := L.sectionMap (determinantEmbedding x.right)
  change x.left * (Y * (sectionMap σP Y.right)⁻¹).left = x.left * Y.left
  rw [left_mul_inv_sectionMap]

end Comparison

section Existence

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

set_option quotPrecheck false in
local notation "𝒪" => (ValuativeRel.valuation F).integer

variable {r n : ℕ} (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem torusPairing_eq_one_of_units
    (hH : ∀ a ∈ (𝒪).toSubmonoid.units, ∀ b ∈ (𝒪).toSubmonoid.units, H a b = 1)
    {t u : Fin r → Fˣ} (ht : ∀ i, t i ∈ (𝒪).toSubmonoid.units)
    (hu : ∀ i, u i ∈ (𝒪).toSubmonoid.units) : torusPairing H c t u = 1 := by
  rw [torusPairing_apply, Finset.prod_eq_one (fun ij _ => hH _ (ht ij.1) _ (hu ij.2)),
    hH _ (Subgroup.prod_mem _ fun i _ => ht i) _ (Subgroup.prod_mem _ fun i _ => hu i), one_zpow,
    one_mul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem diag_const_det (g : GeneralLinear 1 F) :
    diagonalUnits (fun _ : Fin 1 => GeneralLinear.determinant g) = g := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i
  fin_cases j
  simp [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.GeneralLinearGroup.val_det_apply]

/-- Kazhdan–Patterson, existence in Proposition 0.1.3 for `GL₁`: in tame degree the cocycle is
trivial on the integral group, so the distinguished section splits it there. -/
theorem exists_isKPNormalizedIntegralSplitData_rankOne
    (hc : (typeASteinbergProjection 1 F).ker ≤ Subgroup.center (TypeASteinbergGroup 1 F))
    (ψ : (typeASteinbergProjection 1 F).ker →* rootsOfUnity n F)
    (hψ : ∀ α a b, ψ (typeASteinbergDefect α a b) = H⁻¹ a b)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hH : ∀ a ∈ (𝒪).toSubmonoid.units, ∀ b ∈ (𝒪).toSubmonoid.units, H a b = 1)
    (hskew : ∀ x y, H⁻¹ x y * H⁻¹ y x = 1) :
    ∃ D : LocalSplitData (projection (steinbergKPCocycle hc ψ n hn hA H c)),
      IsKPNormalizedIntegralSplitData (steinbergKPCocycle hc ψ n hn hA H c) D hn := by
  let σ := steinbergKPCocycle hc ψ n hn hA H c
  have hσ (g h : GeneralLinear 1 F)
      (hg : g ∈ GeneralLinearGroup.integralSubgroup (Fin 1) (FML.ringOfIntegers F))
      (hh : h ∈ GeneralLinearGroup.integralSubgroup (Fin 1) (FML.ringOfIntegers F)) :
      σ (g, h) = 1 := by
    have hgu := determinant_mem_unitSubgroup (FML.ringOfIntegers F) hg
    have hhu := determinant_mem_unitSubgroup (FML.ringOfIntegers F) hh
    rw [← diag_const_det g, ← diag_const_det h]
    rw [steinbergKPCocycle_diagonal hc ψ n hn hA H c (fun _ x y => hψ _ x y) hskew]
    exact torusPairing_eq_one_of_units H c hH (fun _ => hgu) (fun _ => hhu)
  have hO : IsOpen ((FML.ringOfIntegers F : Subring F) : Set F) :=
    Valuation.isOpen_integer (v := ValuativeRel.valuation F)
  let K : OpenSubgroup (GeneralLinear 1 F) :=
    GeneralLinearGroup.integralOpenSubgroup (Fin 1) (FML.ringOfIntegers F) hO
  let lift : K →* σ.Extension :=
    { toFun g := sectionMap σ g.val
      map_one' := rfl
      map_mul' g h := by
        change sectionMap σ (g.val * h.val) = sectionMap σ g.val * sectionMap σ h.val
        rw [NormalizedTwoCocycle.Extension.sectionMap_mul, hσ _ _ g.property h.property, map_one,
          one_mul] }
  let D := LocalSplitData.ofPowerMapOpenAtOne (localFieldPowerMapOpenAtOne_generalLinear n hn 1)
    σ.ker_projection_le_center (σ.ker_projection_pow n hA) K lift (fun _ => rfl)
  refine ⟨D, rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro k hk
  have he : k.val = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i
    fin_cases j
    simpa using ((GeneralLinear.mem_upperUnipotent_iff (n := 1) (R := F) k.val).mp hk).2 (0 : Fin 1)
  have he' : k = 1 := Subtype.ext he
  rw [he', map_one]
  exact Subgroup.one_mem _

variable (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
  (hψ : ∀ α a b, ψ (typeASteinbergDefect α a b) = H⁻¹ a b)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

include hψ in
/-- Kazhdan–Patterson, existence in Proposition 0.1.3 for `GL_r` with `r ≥ 2`. The tame section
of the special linear cover of rank `r + 1` over the valuation ring is pulled back along the
determinant embedding; it has the diagonal, permutation and unipotent normalizations. -/
theorem exists_isKPNormalizedIntegralSplitData_of_two_le
    (hH : ∀ a ∈ (𝒪).toSubmonoid.units, ∀ b ∈ (𝒪).toSubmonoid.units, H a b = 1)
    (hP : ∀ u ∈ (𝒪).toSubmonoid.units, (u : F) - 1 ∈ principalLevelIdeal F 1 →
      u ∈ (powMonoidHom (α := Fˣ) n).range) (hr : 2 ≤ r) :
    ∃ D : LocalSplitData (projection (steinbergKPCocycle hc ψ n hn hA H c)),
      IsKPNormalizedIntegralSplitData (steinbergKPCocycle hc ψ n hn hA H c) D hn := by
  let σP := steinbergPushoutCocycle (r := r) (F := F) hc ψ
  let σ := steinbergKPCocycle hc ψ n hn hA H c
  have hq : Function.Surjective (projection σP) := projection_surjective σP
  have hc' := σP.ker_projection_le_center
  have hk' := σP.ker_projection_pow n hA
  have hT : HasTrivialCorootDefectsOn n hq hn hc' hk' (tameIwahoriLevel F).V := by
    intro i j hij a ha b hb
    have hab : H⁻¹ a b = 1 := by
      rw [MonoidHom.inv_apply, MonoidHom.inv_apply, hH a ha b hb, inv_one]
    exact steinbergPushout_rootCorootPowerDefect_eq_one_of_symbol hc ψ n hn hA H⁻¹ hψ hij hab
  have hD : ∀ (k : Fin r), ∀ u ∈ (tameIwahoriLevel F).V,
      (u : F) - 1 ∈ (tameIwahoriLevel F).𝔞 → ∀ b : Fˣ,
      rootCorootPowerDefect n hq hn hc' hk' (Fin.castSucc_lt_succ (i := k)).ne u b = 1 :=
    fun _ _ hu hu1 b =>
      steinbergPushout_rootCorootPowerDefect_eq_one hc ψ n hn hA H⁻¹ hψ _ (hP _ hu hu1) b
  let s := tameIntegralSection n hq hn hc' hk' hT hD hr
  have hs : ∀ u, (s u).right = u.val := tameIntegralSection_projects n hq hn hc' hk' hT hD hr
  let t := kpIntegralSplitting (ValuativeRel.valuation F).integer σP H c s hs hH
  let E := steinbergKPCocycle_equiv hc ψ n hn hA H c
  have hO : IsOpen ((FML.ringOfIntegers F : Subring F) : Set F) :=
    Valuation.isOpen_integer (v := ValuativeRel.valuation F)
  let K : OpenSubgroup (GeneralLinear r F) :=
    GeneralLinearGroup.integralOpenSubgroup (Fin r) (FML.ringOfIntegers F) hO
  let lift : K →* σ.Extension := E.symm.toMonoidHom.comp t.val
  have hlift (u : K) : projection σ (lift u) = u.val :=
    (congrArg NormalizedTwoCocycle.Extension.right (E.apply_symm_apply (t.val u))).trans
      (t.property u)
  let D := LocalSplitData.ofPowerMapOpenAtOne (localFieldPowerMapOpenAtOne_generalLinear n hn r)
    σ.ker_projection_le_center (σ.ker_projection_pow n hA) K lift hlift
  have hDlift (k : K) : D.lift k = E.symm
      ⟨(s ⟨determinantEmbedding k.val, determinantEmbedding_mem_integral _ k.property⟩).left,
        k.val⟩ := rfl
  have hmono (k : K) (hk : IsSpecialLinearMonomial (determinantEmbedding k.val)) :
      D.lift k = sectionMap σ k.val := by
    rw [hDlift, MulEquiv.symm_apply_eq]
    apply NormalizedTwoCocycle.Extension.ext
    · rw [steinbergKPCocycle_equiv_left, NormalizedTwoCocycle.Extension.sectionMap_left, one_mul,
        NormalizedTwoCocycle.Extension.sectionMap_right]
      exact congrArg NormalizedTwoCocycle.Extension.left
        (tameIntegralSection_eq_sectionMap n hq hn hc' hk' hT hD hr _ hk)
    · rfl
  refine ⟨D, rfl, ?_, ?_, ?_⟩
  · rintro k ⟨d, hd⟩
    apply hmono
    rw [hd, diagonalUnits_eq_monomialRepresentative]
    exact isSpecialLinearMonomial_determinantEmbedding 1 d
  · rintro k ⟨w, hw⟩
    apply hmono
    rw [hw, permutation_eq_monomialRepresentative]
    exact isSpecialLinearMonomial_determinantEmbedding w 1
  · intro k hk
    let U := (GeneralLinear.BlockShape.singletons r).unipotentSubgroup F
    have hK : U ≤ (slUpperUnipotent (r + 1) F).comap determinantEmbedding := by
      intro g hg
      have hg' : g ∈ GeneralLinear.upperUnipotent r F := by
        rw [← GeneralLinear.BlockShape.singletons_unipotentSubgroup]
        exact hg
      exact determinantEmbedding_mem_upperUnipotent ⟨g, hg'⟩
    have hb (g h : U) :
        H (GeneralLinear.determinant g.val) (GeneralLinear.determinant h.val) = 1 := by
      have hg : g.val ∈ GeneralLinear.upperUnipotent r F := by
        rw [← GeneralLinear.BlockShape.singletons_unipotentSubgroup]
        exact g.property
      rw [determinant_eq_one_of_mem_upperUnipotent hg, map_one, MonoidHom.one_apply]
    let φ₀ := determinantTwistedPullbackSplitting σP determinantEmbedding H (c + 1) hK
      (splitUpperHom n hq hn hc' hk') (splitUpperHom_projects' n hq hn hc' hk') hb
    let φ : U →* σ.Extension := E.symm.toMonoidHom.comp φ₀.val
    have hφ (a : U) : projection σ (φ a) = a.val :=
      (congrArg NormalizedTwoCocycle.Extension.right (E.apply_symm_apply (φ₀.val a))).trans
        (φ₀.property a)
    have huniq := (blockUnipotentSplitting (GeneralLinear.BlockShape.singletons r) n hn
      (projection σ) (projection_surjective σ) σ.ker_projection_le_center
      (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).uniq ⟨φ, hφ⟩
    have hφeq : upperUnipotentLift σ hn = φ := (congrArg Subtype.val huniq).symm
    have hkU : k.val ∈ U := mem_singletons_unipotentSubgroup hk
    show D.lift k ∈ (upperUnipotentLift σ hn).range
    refine ⟨⟨k.val, hkU⟩, ?_⟩
    rw [hφeq]
    refine Eq.trans ?_ (hDlift k).symm
    have hφ₀ : φ₀.val ⟨k.val, hkU⟩ =
        ⟨(s ⟨determinantEmbedding k.val, determinantEmbedding_mem_integral _ k.property⟩).left,
          k.val⟩ := by
      apply NormalizedTwoCocycle.Extension.ext
      · have h := congrArg NormalizedTwoCocycle.Extension.left
          (tameIntegralSection_eq_splitUpperHom n hq hn hc' hk' hT hD hr
            ⟨determinantEmbedding k.val, determinantEmbedding_mem_integral _ k.property⟩
            (hK hkU)).symm
        exact h
      · rfl
    change E.symm (φ₀.val ⟨k.val, hkU⟩) = _
    rw [hφ₀]
    rfl

end Existence

/-- Kazhdan–Patterson, Propositions 0.1.2 and 0.1.3: the cover splits on an open subgroup of
the integral group, and in tame degree it has a unique normalized splitting over the whole
integral group. -/
theorem kpLocalIntegralSplitting : KPLocalIntegralSplittingStatement.{u} := by
  intro F _ _ _ _ r n _ hζ hn H hH c hc ψ hψ hr hA σ
  refine ⟨exists_integral_localSplitData hn H c hc ψ hψ hA, fun habs => ?_⟩
  have htame := tame_of_residueNormalizedAbsoluteValue_eq_one hn habs
  have hHu : ∀ a ∈ (ValuativeRel.valuation F).integer.toSubmonoid.units,
      ∀ b ∈ (ValuativeRel.valuation F).integer.toSubmonoid.units, H a b = 1 :=
    fun _ ha _ hb => pairing_eq_one_of_mem_units hζ hH htame ha hb
  have hP : ∀ u ∈ (ValuativeRel.valuation F).integer.toSubmonoid.units,
      (u : F) - 1 ∈ principalLevelIdeal F 1 → u ∈ (powMonoidHom (α := Fˣ) n).range :=
    fun _ hu hu1 => mem_powers_of_principalLevel_one htame hu hu1
  apply existsUnique_of_exists_isKPNormalizedIntegralSplitData σ hn
  rcases (show r = 1 ∨ 2 ≤ r by omega) with h1 | hr2
  · subst h1
    exact exists_isKPNormalizedIntegralSplitData_rankOne hn H c hc ψ hψ hA hHu
      (inv_pairing_skew hζ hH)
  · exact exists_isKPNormalizedIntegralSplitData_of_two_le hn H c hc ψ hψ hA hHu hP hr2

end Langlands.KazhdanPatterson
