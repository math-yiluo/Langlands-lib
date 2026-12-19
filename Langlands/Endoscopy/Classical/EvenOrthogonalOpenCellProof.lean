import Langlands.Endoscopy.Classical.EvenOrthogonalOpenCellStatement
import Langlands.Endoscopy.GenericIntertwining.CellCriteria
import Langlands.Group.GL.BlockIwahoriBasis
import Langlands.Representation.Aubert.GeneralLinearSpecialization
import Langlands.Representation.Twist.ContinuousCharacterProof

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

open GeneralLinear SelfDualBlocks GenericIntertwining _root_.Topology
open scoped _root_.Matrix Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u

section Conjugation

variable {H : Type*} [Group H]

/-- Conjugation preserves trivial intersections. -/
theorem conjugateSubgroup_inf_eq_bot {A B : Subgroup H} (g : H) (h : A ⊓ B = ⊥) :
    Aubert.General.conjugateSubgroup g A ⊓ Aubert.General.conjugateSubgroup g B = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  have hmem : g⁻¹ * x * g ∈ A ⊓ B :=
    ⟨(Aubert.General.mem_conjugateSubgroup g A x).mp hx.1,
      (Aubert.General.mem_conjugateSubgroup g B x).mp hx.2⟩
  rw [h, Subgroup.mem_bot] at hmem
  calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
    _ = 1 := by rw [hmem]; group

variable [TopologicalSpace H] [IsTopologicalGroup H]

/-- The Levi projection of a conjugated decomposition is the conjugate of the Levi
projection. -/
theorem conjugate_projection_val {P M U : Subgroup H}
    (h : Aubert.General.IsSemidirectDecomposition P M U) (g : H)
    (x : Aubert.General.conjugateSubgroup g P) :
    (((h.conjugate g).projection x : Aubert.General.conjugateSubgroup g M) : H) =
      g * (h.projection ⟨g⁻¹ * x * g, (Aubert.General.mem_conjugateSubgroup g P x).mp x.2⟩ :
        H) * g⁻¹ := by
  set q : P := ⟨g⁻¹ * x * g, (Aubert.General.mem_conjugateSubgroup g P x).mp x.2⟩
  have hm : g * (h.projection q : H) * g⁻¹ ∈ Aubert.General.conjugateSubgroup g M := by
    rw [Aubert.General.mem_conjugateSubgroup]
    convert (h.projection q).2 using 1
    group
  have key := ((h.conjugate g).projection_eq_iff x ⟨_, hm⟩).mpr (by
    rw [Aubert.General.mem_conjugateSubgroup]
    convert h.projection_inv_mul_mem q using 1
    simp only [q]
    group)
  rw [key]

/-- Small open subgroups with a product decomposition `K = (K ∩ A)(K ∩ B)` remain available
after conjugating `A` and `B`. -/
theorem hasFactorBasis_conj {A B : Subgroup H} (g : H)
    (h : ∀ U ∈ 𝓝 (1 : H), ∃ K : Subgroup H, IsOpen (K : Set H) ∧ (K : Set H) ⊆ U ∧
      ∀ k ∈ K, ∃ a ∈ A, ∃ b ∈ B, a ∈ K ∧ b ∈ K ∧ k = a * b) :
    ∀ U ∈ 𝓝 (1 : H), ∃ K : Subgroup H, IsOpen (K : Set H) ∧ (K : Set H) ⊆ U ∧
      ∀ k ∈ K, ∃ a ∈ Aubert.General.conjugateSubgroup g A,
        ∃ b ∈ Aubert.General.conjugateSubgroup g B, a ∈ K ∧ b ∈ K ∧ k = a * b := by
  intro U hU
  have hc : Continuous fun x : H => g * x * g⁻¹ :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hU' : (fun x : H => g * x * g⁻¹) ⁻¹' U ∈ 𝓝 (1 : H) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨K, hKo, hKU, hK⟩ := h _ hU'
  refine ⟨Aubert.General.conjugateSubgroup g K, ?_, ?_, ?_⟩
  · have hset : (Aubert.General.conjugateSubgroup g K : Set H) =
        (fun x => g⁻¹ * x * g) ⁻¹' (K : Set H) := by
      ext x
      exact Aubert.General.mem_conjugateSubgroup g K x
    rw [hset]
    exact hKo.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  · intro x hx
    have hx' := hKU ((Aubert.General.mem_conjugateSubgroup g K x).mp hx)
    simpa [mul_assoc] using hx'
  · intro x hx
    obtain ⟨a, ha, b, hb, haK, hbK, hab⟩ :=
      hK _ ((Aubert.General.mem_conjugateSubgroup g K x).mp hx)
    refine ⟨g * a * g⁻¹, ?_, g * b * g⁻¹, ?_, ?_, ?_, ?_⟩
    · rw [Aubert.General.mem_conjugateSubgroup]
      convert ha using 1
      group
    · rw [Aubert.General.mem_conjugateSubgroup]
      convert hb using 1
      group
    · rw [Aubert.General.mem_conjugateSubgroup]
      convert haK using 1
      group
    · rw [Aubert.General.mem_conjugateSubgroup]
      convert hbK using 1
      group
    · calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
        _ = g * (a * b) * g⁻¹ := by rw [hab]
        _ = g * a * g⁻¹ * (g * b * g⁻¹) := by group

end Conjugation

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}

theorem isClosed_standardParabolic (s : StandardFlag m d) :
    IsClosed ((standardParabolic F s).P : Set (points m d)) :=
  (Aubert.General.isClosed_conjugateSubgroup (basis s)
    ((shape (SplitBC.cutLabel .sp (cells s))).isClosed_parabolic F.Carrier)).preimage
      continuous_subtype_val

theorem closedStatement : ClosedStatement.{u} := fun F _ _ s =>
  ⟨isClosed_standardParabolic F s, isClosed_cellDomain F s⟩

theorem continuous_standardParabolic_projection (s : StandardFlag m d) :
    Continuous (standardParabolic F s).split.projection := by
  refine CellCriteria.continuous_projection_comap
    ((shape (SplitBC.cutLabel .sp (cells s))).generalSemidirectDecomposition.conjugate
      (basis s))
    (factorClosed_conj (basis s)
      (isFormGroup_of s _ (transportedGram_basis s)).factorClosed_levi) ?_
  have h0 : Continuous fun g : (shape (SplitBC.cutLabel .sp (cells s))).parabolic F.Carrier =>
      (((shape (SplitBC.cutLabel .sp (cells s))).generalSemidirectDecomposition.projection g :
        (shape (SplitBC.cutLabel .sp (cells s))).leviSubgroup F.Carrier) :
          GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier) := by
    have h : (fun g : (shape (SplitBC.cutLabel .sp (cells s))).parabolic F.Carrier =>
        (((shape (SplitBC.cutLabel .sp (cells s))).generalSemidirectDecomposition.projection g :
          (shape (SplitBC.cutLabel .sp (cells s))).leviSubgroup F.Carrier) :
            GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)) =
        fun g => (shape (SplitBC.cutLabel .sp (cells s))).leviEmbedding F.Carrier
          ((shape (SplitBC.cutLabel .sp (cells s))).leviProjection F.Carrier g) := by
      funext g
      rw [BlockShape.generalSemidirectDecomposition_projection]
      rfl
    rw [h]
    exact ((shape (SplitBC.cutLabel .sp (cells s))).leviEmbeddingContinuous F.Carrier).continuous.comp
      ((shape (SplitBC.cutLabel .sp (cells s))).leviProjectionContinuous F.Carrier).continuous
  have hq : Continuous fun x : Aubert.General.conjugateSubgroup (basis s)
      ((shape (SplitBC.cutLabel .sp (cells s))).parabolic F.Carrier) =>
      (⟨(basis s)⁻¹ * x * basis s, (Aubert.General.mem_conjugateSubgroup (basis s) _
        (x : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)).mp x.2⟩ :
        (shape (SplitBC.cutLabel .sp (cells s))).parabolic F.Carrier) :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have hc := ((continuous_const (y := basis s)).mul (h0.comp hq)).mul
    (continuous_const (y := (basis s)⁻¹))
  convert hc using 1
  funext x
  exact conjugate_projection_val _ _ x

theorem projectionStatement : ProjectionStatement.{u} := fun F _ _ s =>
  continuous_standardParabolic_projection F s

/-- The Whittaker character reads the sum of the first `m` adjacent entries. -/
theorem whittaker_val (ψ : AddChar F.Carrier ℂ) (a : unipotent m d) :
    ((whittaker m d ψ a : ℂˣ) : ℂ) = ψ (∑ i : Fin m,
      (((a : points m d) : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier) :
        Matrix (Coord m) (Coord m) F.Carrier)
          ⟨i, by simp only [SplitBC.size]; omega⟩ ⟨i + 1, by simp only [SplitBC.size]; omega⟩) := by
  change ψ (((∏ i : Fin m, coordinate d i) a).toAdd) = _
  simp only [MonoidHom.finsetProd_apply, toAdd_prod]
  rfl

theorem whittakerKernelStatement : WhittakerKernelStatement.{u} := by
  intro p _ F m d s ψ
  set χ := (whittaker m d ψ.complex).comp (Subgroup.inclusion (jacquetCell F s).le)
  have hval : ∀ a, ((χ a : ℂˣ) : ℂ) = ψ.complex (∑ i : Fin m,
      (((a : points m d) : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier) :
        Matrix (Coord m) (Coord m) F.Carrier)
          ⟨i, by simp only [SplitBC.size]; omega⟩ ⟨i + 1, by simp only [SplitBC.size]; omega⟩) :=
    fun a => whittaker_val F ψ.complex _
  have hcont : Continuous χ := by
    refine Units.isEmbedding_val₀.continuous_iff.mpr ?_
    have hfun : (Units.val ∘ fun a => χ a) = fun a : (jacquetCell F s).domain =>
        ψ.complex (∑ i : Fin m,
        (((a : points m d) : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier) :
          Matrix (Coord m) (Coord m) F.Carrier)
            ⟨i, by simp only [SplitBC.size]; omega⟩
            ⟨i + 1, by simp only [SplitBC.size]; omega⟩) :=
      funext hval
    rw [hfun]
    refine ψ.continuous_complex.comp (continuous_finsetSum _ fun i _ => ?_)
    exact (Units.continuous_val.comp
      (continuous_subtype_val.comp continuous_subtype_val)).matrix_elem _ _
  exact isOpen_ker_of_continuous_complex_character χ hcont

/-- Arbitrarily small open subgroups of `GL_N(F)` are products of their parts in the
block parabolic subgroup and in the opposite radical. -/
theorem exists_parabolic_mul_opposite {N : ℕ} (B : BlockShape N) :
    ∀ U ∈ 𝓝 (1 : GeneralLinear N F.Carrier),
      ∃ K : Subgroup (GeneralLinear N F.Carrier),
        IsOpen (K : Set (GeneralLinear N F.Carrier)) ∧
        (K : Set (GeneralLinear N F.Carrier)) ⊆ U ∧
        ∀ k ∈ K, ∃ a ∈ B.parabolic F.Carrier,
          ∃ v ∈ B.oppositeUnipotentSubgroup F.Carrier, a ∈ K ∧ v ∈ K ∧ k = a * v := by
  intro U hU
  obtain ⟨K, -, hKU, hK⟩ :=
    B.exists_compactOpenSubgroup_hasBlockIwahoriFactorization F.canonicalTopologicalData hU
  refine ⟨K.toSubgroup, K.isOpen, hKU, fun k hk => ?_⟩
  obtain ⟨⟨x, y, z⟩, hxyz⟩ := hK.1.2 ⟨k⁻¹, K.toSubgroup.inv_mem hk⟩
  have he : k⁻¹ = x.val * y.val * z.val := by
    have := congrArg Subtype.val hxyz
    simpa using this.symm
  refine ⟨z.val⁻¹ * y.val⁻¹, ?_, x.val⁻¹, ?_, ?_, ?_, ?_⟩
  · exact Subgroup.mul_mem _
      (Subgroup.inv_mem _ (B.unipotentSubgroup_le_parabolic F.Carrier z.2.2))
      (Subgroup.inv_mem _ (B.leviSubgroup_le_parabolic F.Carrier y.2.2))
  · exact Subgroup.inv_mem _ x.2.2
  · exact K.toSubgroup.mul_mem (K.toSubgroup.inv_mem z.2.1) (K.toSubgroup.inv_mem y.2.1)
  · exact K.toSubgroup.inv_mem x.2.1
  · calc k = (k⁻¹)⁻¹ := (inv_inv k).symm
      _ = z.val⁻¹ * y.val⁻¹ * x.val⁻¹ := by rw [he]; group

/-- The big cell: multiplication `P × N̄ → G` is an open embedding. -/
theorem isOpenEmbedding_parabolic_mul_opposite (s : StandardFlag m d) :
    IsOpenEmbedding (fun q : (standardParabolic F s).P × (jacquetCell F s).opp =>
      (q.1 : points m d) * (q.2 : points m d)) :=
  CellCriteria.isOpenEmbedding_mul_comap
    (conjugateSubgroup_inf_eq_bot (basis s)
      (parabolic_inf_oppositeUnipotentSubgroup F.Carrier (SplitBC.cutLabel_monotone _)))
    (factorClosed_conj (basis s)
      (isFormGroup_of s _ (transportedGram_basis s)).factorClosed_cell)
    (hasFactorBasis_conj (basis s) (exists_parabolic_mul_opposite F _))

theorem openCellStatement : OpenCellStatement.{u} := fun F _ _ s =>
  CellCriteria.isOpenEmbedding_conj_cell _ (jacquetCell F s).mem_domain
    (isOpenEmbedding_parabolic_mul_opposite F s)

section Integral

/-- A monomial matrix with coefficients `±1` is integral. -/
theorem monomial_mem_integralSubgroup {N : ℕ} (σ : Equiv.Perm (Fin N))
    (c : Fin N → F.Carrierˣ) (hc : ∀ y, c y = 1 ∨ c y = -1) :
    monomial σ c ∈ GeneralLinearGroup.integralSubgroup (Fin N)
      (ValuativeRel.valuation F.Carrier).integer := by
  have hsign : ∀ u : F.Carrierˣ, u = 1 ∨ u = -1 →
      (u : F.Carrier) ∈ (ValuativeRel.valuation F.Carrier).integer := by
    rintro u (rfl | rfl)
    · exact Subring.one_mem _
    · simp
  rw [GeneralLinearGroup.mem_integralSubgroup]
  constructor
  · intro x y
    rw [monomial_apply]
    split_ifs
    · exact hsign _ (hc y)
    · exact zero_mem _
  · intro x y
    rw [monomial_inv_apply]
    split_ifs
    · exact hsign _ (by rcases hc x with h | h <;> simp [h])
    · exact zero_mem _

theorem sign_mul {K : Type*} [Monoid K] [HasDistribNeg K] {a b : K} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- Each coefficient of a long matrix is a sign. -/
theorem longCoeff_eq_or {K : Type*} [Field K] [NeZero (2 : K)] (c : Cuts (m + 1))
    (y : Coord m) : longCoeff K c y = 1 ∨ longCoeff K c y = -1 := by
  have h1 : SplitBC.longCoeff .sp K c y = 1 ∨ SplitBC.longCoeff .sp K c y = -1 := by
    have hs : SplitBC.pinScale .sp K = 1 := by simp [SplitBC.pinScale]
    have hg : SplitBC.pinSign .sp K = 1 := by simp [SplitBC.pinSign]
    unfold SplitBC.longCoeff
    rw [hs, hg]
    split_ifs
    · rw [mul_one]
      exact neg_one_pow_eq_or _ _
    · rw [one_mul, inv_one, mul_one]
      exact neg_one_pow_eq_or _ _
    · exact neg_one_pow_eq_or _ _
  have h2 : signFix K c y = 1 ∨ signFix K c y = -1 := by
    unfold signFix
    refine sign_mul ?_ ?_
    · split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · split_ifs
      · exact neg_one_pow_eq_or _ _
      · exact Or.inl rfl
  exact sign_mul h1 h2

end Integral

theorem isOpen_integralModel (s : StandardFlag m d) :
    IsOpen (integralModel F s : Set (points m d)) := by
  have hO : IsOpen ((ValuativeRel.valuation F.Carrier).integer : Set F.Carrier) :=
    (ValuativeRel.valuation F.Carrier).isOpen_integer
  have hI := GeneralLinearGroup.isOpen_integralSubgroup (Coord m) _ hO
  have hset : (Aubert.General.conjugateSubgroup (basis s)
      (GeneralLinearGroup.integralSubgroup (Coord m) (ValuativeRel.valuation F.Carrier).integer) :
        Set (GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)) =
      (fun x => (basis s)⁻¹ * x * basis s) ⁻¹'
        (GeneralLinearGroup.integralSubgroup (Coord m) (ValuativeRel.valuation F.Carrier).integer :
          Set (GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)) := by
    ext x
    exact Aubert.General.mem_conjugateSubgroup _ _ x
  have hc : IsOpen (Aubert.General.conjugateSubgroup (basis s)
      (GeneralLinearGroup.integralSubgroup (Coord m) (ValuativeRel.valuation F.Carrier).integer) :
        Set (GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)) := by
    rw [hset]
    exact hI.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  exact hc.preimage continuous_subtype_val

theorem isCompact_integralModel (s : StandardFlag m d) :
    IsCompact (integralModel F s : Set (points m d)) := by
  have hO : IsCompact ((ValuativeRel.valuation F.Carrier).integer : Set F.Carrier) :=
    IsNonarchimedeanLocalField.isCompact_closedBall F.Carrier 1
  have hI := GeneralLinearGroup.isCompact_integralSubgroup (Coord m) _ hO
  let e : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier ≃ₜ
      GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier :=
    (Homeomorph.mulLeft (basis s)⁻¹).trans (Homeomorph.mulRight (basis s))
  have he : IsCompact (e ⁻¹' (GeneralLinearGroup.integralSubgroup (Coord m)
      (ValuativeRel.valuation F.Carrier).integer :
        Set (GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier))) :=
    e.isCompact_preimage.mpr hI
  have hset : (Aubert.General.conjugateSubgroup (basis s)
      (GeneralLinearGroup.integralSubgroup (Coord m) (ValuativeRel.valuation F.Carrier).integer) :
        Set (GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)) =
      e ⁻¹' (GeneralLinearGroup.integralSubgroup (Coord m)
        (ValuativeRel.valuation F.Carrier).integer :
          Set (GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)) := by
    ext x
    simp [e]
  rw [← hset] at he
  exact (isClosed_points F m d).isClosedEmbedding_subtypeVal.isCompact_preimage he

theorem long_mem_integralModel (s : StandardFlag m d) :
    (jacquetCell F s).long ∈ integralModel F s := by
  rw [integralModel, Subgroup.mem_comap, Aubert.General.mem_conjugateSubgroup]
  change (basis s)⁻¹ * long s * basis s ∈ _
  have hlong : (basis s)⁻¹ * long s * basis s = turn s * longMatrix F.Carrier (cells s) := by
    rw [long]
    group
  rw [hlong]
  refine Subgroup.mul_mem _ ?_ (monomial_mem_integralSubgroup F _ _ (longCoeff_eq_or _))
  rcases s with ⟨c, _ | r⟩
  · exact Subgroup.one_mem _
  · simp only [turn]
    split_ifs
    · exact monomial_mem_integralSubgroup F _ _ (fun _ => Or.inl rfl)
    · exact Subgroup.one_mem _

theorem integralModelStatement : IntegralModelStatement.{u} := fun F _ _ s =>
  ⟨isCompact_integralModel F s, isOpen_integralModel F s, long_mem_integralModel F s⟩

theorem openCellHypothesesStatement : OpenCellHypothesesStatement.{u} :=
  ⟨closedStatement, openCellStatement, integralModelStatement, whittakerKernelStatement,
    projectionStatement⟩

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
