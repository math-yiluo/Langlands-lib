import Langlands.Global.AdelicStandardIntertwiningWallShiftStatement
import Langlands.Global.AdelicStandardWeylSteps
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.ArthurParabolicSpacesProof
import Langlands.Global.AdelicWavePacketStandardChamber
import Langlands.GroupScheme.Rational.ParabolicStrictWeylDisplacement

/-! # Proof of the wall shift of intertwining operators

`standardIntertwiningWallShift` proves `StandardIntertwiningWallShiftStatement`: for a Weyl element
`s ∈ Ω(S, S₂)` fixing the wall `⟨μ, α^∨⟩ = 0` of `𝔞_S^*`, the intertwining operator `M(s, λ)`
is unchanged when `λ` is translated by a parameter `δ` with `⟨δ, α^∨⟩ = 0`.

* `WallShift.intertwiningOperator_add_of_wall`: the argument for a standard parabolic family. A
  regular point of `𝔞_L^*`, `L = S ∪ {α}`, is fixed by `s`; hence `S₂ ⊆ L` and `s` lies in the
  Weyl group of `M_L`, so `s` has a representative in `M_L(F)`, and `δ` is the restriction of a
  parameter of `P_L`, under which the operator is invariant.
* `standardIntertwiningWallShift`: the standard parabolic family of `(i, ν)`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global.WallShift

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurParabolicSpaces
  Langlands.Aubert.General.RationalPointFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

omit [NumberField F] [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Restriction of real characters along a composite is the composite of the restrictions. -/
theorem restrictReal_comp_apply {H₁ H₂ H₃ : GroupScheme (Spec (CommRingCat.of F))}
    (g : H₁ ⟶ H₂) (f : H₂ ⟶ H₃) (x : ℝ ⊗[ℤ] rationalCharacters H₃) :
    rationalCharacterRestrictReal (g ≫ f) x =
      rationalCharacterRestrictReal g (rationalCharacterRestrictReal f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s χ =>
    simp only [rationalCharacterRestrictReal_tmul, characterRestrict_comp, AddMonoidHom.comp_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [NumberField F] [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- A complex parameter is the sum of its complexified real part and `i` times its complexified
imaginary part. -/
theorem eq_complexify_add_I_smul {H : GroupScheme (Spec (CommRingCat.of F))}
    (ν : ComplexCharacterParameter F H) :
    ν = ImaginaryAxis.complexify (parameterRealPart F H ν) + Complex.I •
      ImaginaryAxis.complexify
        (AlgebraTensorModule.map Complex.imLm (LinearMap.id : rationalCharacters H →ₗ[ℤ] _) ν) := by
  induction ν using TensorProduct.inductionOn with
  | tmul s χ =>
    simp only [parameterRealPart_tmul, AlgebraTensorModule.map_tmul, Complex.imLm_coe,
      LinearMap.id_coe, id_eq, ImaginaryAxis.complexify_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, ← TensorProduct.add_tmul]
    congr 1
    rw [mul_comm]
    exact (Complex.re_add_im s).symm
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, smul_add]
    conv_lhs => rw [hx, hy]
    abel

omit [NumberField F] [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Restriction of parameters commutes with complexification. -/
theorem parameterRestrict_complexify {H₁ H₂ : GroupScheme (Spec (CommRingCat.of F))}
    (e : H₁ ⟶ H₂) (y : RealCharacterParameter F H₂) :
    parameterRestrict e (ImaginaryAxis.complexify y) =
      ImaginaryAxis.complexify (rationalCharacterRestrictReal e y) := by
  induction y using TensorProduct.inductionOn with
  | tmul r χ => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

omit [NumberField F] [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The pairing of the real part of a complex parameter is the real part of its pairing. -/
theorem realParameterPairing_realPart {H : GroupScheme (Spec (CommRingCat.of F))}
    (ν : ComplexCharacterParameter F H) (v : RealCharacterDual F H) :
    realParameterPairing F H (parameterRealPart F H ν) v = (complexParameterPairing F H ν v).re := by
  induction ν using TensorProduct.inductionOn with
  | tmul s χ =>
    rw [parameterRealPart_tmul, realParameterPairing_tmul, complexParameterPairing_tmul]
    simp [Complex.mul_re]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, Complex.add_re, hx, hy]

omit [NumberField F] [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The pairing of the imaginary part of a complex parameter is the imaginary part of its
pairing. -/
theorem realParameterPairing_imPart {H : GroupScheme (Spec (CommRingCat.of F))}
    (ν : ComplexCharacterParameter F H) (v : RealCharacterDual F H) :
    realParameterPairing F H
        (AlgebraTensorModule.map Complex.imLm (LinearMap.id : rationalCharacters H →ₗ[ℤ] _) ν) v =
      (complexParameterPairing F H ν v).im := by
  induction ν using TensorProduct.inductionOn with
  | tmul s χ =>
    rw [AlgebraTensorModule.map_tmul, realParameterPairing_tmul, complexParameterPairing_tmul]
    simp [Complex.mul_im]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, Complex.add_im, hx, hy]



/-- The real parameters of `P_J` whose restriction to the torus lies in the range of the
restriction from `P_L ⊇ P_J` are restrictions of real parameters of `P_L`. -/
theorem exists_restrictReal_of_mem_range {J L : StandardIndex F G fam.i fam.ν}
    (e : fam.P J ⟶ fam.P L) (he : e ≫ fam.p L = fam.p J)
    {x : RealCharacterParameter F (fam.P J)}
    (hx : fam.torusRestrictReal J x ∈ LinearMap.range (fam.torusRestrictReal L)) :
    ∃ y : RealCharacterParameter F (fam.P L), rationalCharacterRestrictReal e y = x := by
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, fam.torusRestrictReal_injective J ?_⟩
  rw [← hy]
  change rationalCharacterRestrictReal (fam.torus J ≫ fam.l J)
      (rationalCharacterRestrictReal e y) = rationalCharacterRestrictReal (fam.torus L ≫ fam.l L) y
  rw [← restrictReal_comp_apply, Category.assoc, fam.torus_comp_factor e he]

omit [NumberField F] [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The change of inverse conjugation by an inner automorphism of the source Levi does not change
the real transported parameter. -/
theorem realWeylParameter_comp_innerIso_inv {P M Q M' : GroupScheme (Spec (CommRingCat.of F))}
    (l : M ⟶ P) (c : M' ⟶ M) (π' : Q ⟶ M')
    (z : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ M.X) :
    realWeylParameter (F := F) l (c ≫ (M.innerIso z).inv) π' = realWeylParameter l c π' := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s χ
  have hχ : characterRestrict (M.innerIso z).inv (characterRestrict l χ) =
      characterRestrict l χ := by
    apply Additive.toMul.injective
    rw [characterRestrict_apply, ← innerIso_inv_hom]
    exact DominantMultiple.innerIso_hom_comp_character z⁻¹ (characterRestrict l χ)
  change s ⊗ₜ[ℤ] characterRestrict (π' ≫ (c ≫ (M.innerIso z).inv) ≫ l) χ =
    s ⊗ₜ[ℤ] characterRestrict (π' ≫ c ≫ l) χ
  simp only [Category.assoc, characterRestrict_comp, AddMonoidHom.comp_apply, hχ]

omit [NumberField F] in
/-- For a normalizer representative `W` of a Weyl conjugation from `P_I` to `P_K`, restriction to
the maximal split torus carries the transported real parameter to the Weyl translate. -/
theorem torusRestrictReal_realWeylParameter {I K : StandardIndex F G fam.i fam.ν}
    {W : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} (hW : W ∈ normalizerPoints fam.i)
    {C : fam.M K ⟶ fam.M I}
    (hC : IsWeylConjugation (fam.p I) (fam.l I) (fam.p K) (fam.l K) W C)
    {π : fam.P K ⟶ fam.M K} (hπ : fam.l K ≫ π = 𝟙 (fam.M K))
    (x : RealCharacterParameter F (fam.P I)) :
    fam.torusRestrictReal K (realWeylParameter (fam.l I) C π x) =
      relativeWeylRealCharacterAction fam.i (QuotientGroup.mk ⟨W, hW⟩)
        (fam.torusRestrictReal I x) := by
  have htor := fam.torus_comp_weylConjugation hW hC
  induction x using TensorProduct.inductionOn with
  | tmul s χ =>
    change s ⊗ₜ[ℤ] characterRestrict (fam.torus K ≫ fam.l K)
        (characterRestrict (π ≫ C ≫ fam.l I) χ) =
      s ⊗ₜ[ℤ] relativeWeylCharacterAction fam.i (QuotientGroup.mk ⟨W, hW⟩)
        (characterRestrict (fam.torus I ≫ fam.l I) χ)
    congr 1
    rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp]
    rw [show (fam.torus K ≫ fam.l K) ≫ π ≫ C ≫ fam.l I = fam.torus K ≫ C ≫ fam.l I by
      simp only [Category.assoc, reassoc_of% hπ], htor, characterRestrict_comp,
      AddMonoidHom.comp_apply]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Core of the wall shift**, for a standard parabolic family. Let `L = I ∪ {α}`, let `D` be
reflection data whose coroot annihilators are the images of the parameter spaces, let `y₀` be a
real parameter of `P_L` regular for `L`, and let `(w, c)` present `s` from `P_I` to `P_{I₂}` such
that `s` fixes every parameter of `P_I` vanishing on the coroot of `α`. Then the intertwining
operator of `(w, c)` is invariant under parameters `δ` of `P_I` vanishing on the coroot of `α`. -/
theorem intertwiningOperator_add_of_wall [∀ J, IsClosedImmersion (fam.p J).hom.hom.left]
    (D : RelativeRootReflectionData fam.i)
    (hrange : ∀ J : StandardIndex F G fam.i fam.ν,
      LinearMap.range (fam.torusRestrictReal J) = corootAnnihilator fam.i D J.val)
    {I I₂ L : StandardIndex F G fam.i fam.ν} {α : characterLattice fam.T}
    (hα : α ∈ simpleRelativeRoots fam.i fam.ν) (hL : L.val = insert α I.val)
    (y₀ : RealCharacterParameter F (fam.P L))
    (hy₀ : ∀ β (hβ : β ∈ simpleRelativeRoots fam.i fam.ν), β ∉ L.val →
      0 < pair fam.T (fam.torusRestrictReal L y₀) ((1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨β, hβ.1.1⟩))
    {π₂ : fam.P I₂ ⟶ fam.M I₂} (hπ₂ : fam.l I₂ ≫ π₂ = 𝟙 (fam.M I₂))
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : fam.M I₂ ⟶ fam.M I}
    (hw : IsWeylConjugation (fam.p I) (fam.l I) (fam.p I₂) (fam.l I₂) w c)
    (hfix : ∀ mu : RealCharacterParameter F (fam.P I),
      pair fam.T (fam.torusRestrictReal I mu) ((1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨α, hα.1.1⟩) = 0 →
        fam.torusRestrictReal I₂ (realWeylParameter (fam.l I) c π₂ mu) =
          fam.torusRestrictReal I mu)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p I) K)
    (hK₂ : IsIwasawaCompact (fam.p I₂) K) (φ : AdelicGroupPoints F G → ℂ)
    (hφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)) φ)
    (mu delta : ComplexCharacterParameter F (fam.P I))
    (hre : pair fam.T (fam.torusRestrictReal I (parameterRealPart F _ delta))
      ((1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨α, hα.1.1⟩) = 0)
    (him : pair fam.T (fam.torusRestrictReal I (AlgebraTensorModule.map Complex.imLm
      (LinearMap.id : rationalCharacters (fam.P I) →ₗ[ℤ] _) delta))
      ((1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨α, hα.1.1⟩) = 0)
    (g : AdelicGroupPoints F G) :
    hK.intertwiningOperator hK₂ (fam.iU I) (fam.l I) (fam.iU I₂) c π₂ w φ (mu + delta) g =
      hK.intertwiningOperator hK₂ (fam.iU I) (fam.l I) (fam.iU I₂) c π₂ w φ mu g := by
  classical
  have hαroot : α ∈ relativeRoots fam.i := hα.1.1
  -- The inclusion `P_I → P_L`.
  have hIL : I ≤ L := by
    change I.val ⊆ L.val
    rw [hL]
    exact Set.subset_insert _ _
  have := fam.mono_p_left L
  have hle := (fam.le_iff_range_le I L).mp hIL
  let e : fam.P I ⟶ fam.P L := SubgroupFunctor.rangeFactor (fam.p I) (fam.p L) hle
  have he : e ≫ fam.p L = fam.p I := SubgroupFunctor.rangeFactor_comp _ _ hle
  -- The regular point `x₀ = y₀|_T` of `𝔞_L^*`.
  have hx₀L : fam.torusRestrictReal L y₀ ∈ corootAnnihilator fam.i D L.val := by
    rw [← hrange L]
    exact ⟨y₀, rfl⟩
  have hx₀L' := hx₀L
  rw [mem_corootAnnihilator] at hx₀L'
  have hx₀α : pair fam.T (fam.torusRestrictReal L y₀) ((1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨α, hαroot⟩) = 0 :=
    hx₀L' ⟨α, hαroot⟩ (by rw [hL]; exact Set.mem_insert _ _)
  set mu₀ := rationalCharacterRestrictReal e y₀ with hmu₀def
  have hmu₀ : fam.torusRestrictReal I mu₀ = fam.torusRestrictReal L y₀ := by
    change rationalCharacterRestrictReal (fam.torus I ≫ fam.l I)
        (rationalCharacterRestrictReal e y₀) =
      rationalCharacterRestrictReal (fam.torus L ≫ fam.l L) y₀
    rw [← restrictReal_comp_apply, Category.assoc, fam.torus_comp_factor e he]
  have h1 : fam.torusRestrictReal I₂ (realWeylParameter (fam.l I) c π₂ mu₀) =
      fam.torusRestrictReal L y₀ :=
    (hfix mu₀ (by rw [hmu₀]; exact hx₀α)).trans hmu₀
  -- `I₂ ⊆ L`.
  have hI₂L : I₂ ≤ L := by
    intro β hβ
    by_contra hβL
    have hβsimple := I₂.property hβ
    have hpos := hy₀ β hβsimple hβL
    have hx₀I₂ : fam.torusRestrictReal L y₀ ∈ corootAnnihilator fam.i D I₂.val := by
      rw [← hrange I₂]
      exact ⟨_, h1⟩
    rw [mem_corootAnnihilator] at hx₀I₂
    have h0 := hx₀I₂ ⟨β, hβsimple.1.1⟩ hβ
    linarith
  -- A normalizing representative `n₀ = w z₀`; its Weyl class lies in `W_L`.
  obtain ⟨z₀, hn₀⟩ := fam.exists_normalizerPoints_mul_levi hw
  let n₀ : normalizerPoints fam.i := ⟨_, hn₀⟩
  have hw₀ := hw.mul_right_levi z₀
  have hfixx₀ : relativeWeylRealCharacterAction fam.i (QuotientGroup.mk n₀)
      (fam.torusRestrictReal L y₀) = fam.torusRestrictReal L y₀ := by
    rw [← hmu₀, ← torusRestrictReal_realWeylParameter fam hn₀ hw₀ hπ₂ mu₀,
      realWeylParameter_comp_innerIso_inv, hmu₀]
    exact h1
  have hW : (QuotientGroup.mk n₀ : relativeWeylGroup fam.i) ∈
      standardRelativeWeylGroup fam.i fam.ν L.val := by
    have hpos : ∀ β : SimpleRoot fam.i fam.ν, β.val ∉ L.val →
        0 < pair fam.T (fam.torusRestrictReal L y₀)
          ((1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨β.val, β.property.1.1⟩) :=
      fun β hβL => hy₀ β.val β.property hβL
    have hnn : ∀ β : SimpleRoot fam.i fam.ν,
        0 ≤ pair fam.T (fam.torusRestrictReal L y₀)
          ((1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨β.val, β.property.1.1⟩) := by
      intro β
      by_cases hβL : β.val ∈ L.val
      · exact (hx₀L' ⟨β.val, β.property.1.1⟩ hβL).ge
      · exact (hpos β hβL).le
    apply ((fam.rootPresentation L).restrict_displacement_eq_zero_iff fam.connectedReductive D
      (fam.torusRestrictReal L y₀) hnn hpos (QuotientGroup.mk n₀)).mp
    rw [relativeWeylDisplacement_apply]
    change rationalCharacterRestrictReal _ (fam.torusRestrictReal L y₀ -
      relativeWeylRealCharacterAction fam.i (QuotientGroup.mk n₀)
        (fam.torusRestrictReal L y₀)) = 0
    rw [hfixx₀, sub_self, map_zero]
  -- A representative `m = w z` of `s` in `M_L(F)`.
  obtain ⟨-, hfinB, -⟩ := relativeWeylCoxeter F G fam.connectedReductive fam.T fam.i
    fam.maximalSplit fam.ν fam.generic
  obtain ⟨m, hmL, hmmk⟩ := (mem_standardRelativeWeylGroup_iff fam.i fam.ν).mp hW
  obtain ⟨IL, hIL'⟩ := fam.exists_rootSet_eq I
  have hcent : (n₀⁻¹ * m).val ∈ centralizerPoints fam.i :=
    Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hmmk.symm)
  have hy : w⁻¹ * m.val ∈ standardLeviPoints fam.i fam.ν I.val := by
    have e1 : w⁻¹ * m.val = (z₀ ≫ (fam.l I ≫ fam.p I).hom.hom) * (n₀⁻¹ * m).val := by
      change w⁻¹ * m.val = (z₀ ≫ (fam.l I ≫ fam.p I).hom.hom) *
        ((w * (z₀ ≫ (fam.l I ≫ fam.p I).hom.hom))⁻¹ * m.val)
      group
    have h3 : (n₀⁻¹ * m).val ∈ standardLeviPoints fam.i fam.ν I.val :=
      hIL' ▸ centralizerPoints_le_levi fam.i fam.ν IL hcent
    rw [e1]
    exact Subgroup.mul_mem _ ((fam.mem_standardLeviPoints_iff I _).mpr ⟨z₀, rfl⟩) h3
  obtain ⟨z, hz⟩ := (fam.mem_standardLeviPoints_iff I _).mp hy
  have hmz : m.val = w * (z ≫ (fam.l I ≫ fam.p I).hom.hom) := by
    rw [hz, mul_inv_cancel_left]
  have hmL' : w * (z ≫ (fam.l I ≫ fam.p I).hom.hom) ∈ standardLeviPoints fam.i fam.ν L.val := by
    rw [← hmz]
    exact hmL
  obtain ⟨zL, hzL⟩ := (fam.mem_standardLeviPoints_iff L _).mp hmL'
  have hyL : w * (z ≫ (fam.l I ≫ fam.p I).hom.hom) =
      (zL ≫ (fam.l L).hom.hom) ≫ (fam.p L).hom.hom := by
    rw [← hzL, Grp.comp_hom_hom, Category.assoc]
  -- Change of representative.
  obtain ⟨hwz, -, hop⟩ := intertwiningRightLeviRepresentative F G (fam.P I) (fam.M I) (fam.U I)
    (fam.P I₂) (fam.M I₂) (fam.U I₂) (fam.p I) (fam.iU I) (fam.l I) (fam.p I₂) (fam.iU I₂)
    (fam.l I₂) π₂ w c z hw (fam.isCompatible I).levi (fam.isUnipotentRadical I) K hK hK₂ φ hφ
  rw [← hop (mu + delta) g, ← hop mu g]
  -- The lift of `delta` to `P_L`.
  have hlift : ∀ x : RealCharacterParameter F (fam.P I),
      pair fam.T (fam.torusRestrictReal I x) ((1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨α, hαroot⟩) = 0 →
        ∃ y : RealCharacterParameter F (fam.P L), rationalCharacterRestrictReal e y = x := by
    intro x hx
    apply exists_restrictReal_of_mem_range fam e he
    rw [hrange L]
    have hxI : fam.torusRestrictReal I x ∈ corootAnnihilator fam.i D I.val := by
      rw [← hrange I]
      exact ⟨x, rfl⟩
    rw [mem_corootAnnihilator] at hxI ⊢
    intro β hβ
    rw [hL] at hβ
    rcases hβ with hβ | hβ
    · have hβα : β = ⟨α, hαroot⟩ := Subtype.ext hβ
      subst hβα
      exact hx
    · exact hxI β hβ
  obtain ⟨y₁, hy₁⟩ := hlift _ hre
  obtain ⟨y₂, hy₂⟩ := hlift _ him
  have hδL : parameterRestrict e (ImaginaryAxis.complexify y₁ +
      Complex.I • ImaginaryAxis.complexify y₂) = delta := by
    rw [map_add, map_smul, parameterRestrict_complexify, parameterRestrict_complexify, hy₁, hy₂]
    exact (eq_complexify_add_I_smul delta).symm
  rw [← hδL]
  -- Invariance under parameters of `P_L`.
  have hle₂ := (fam.le_iff_range_le I₂ L).mp hI₂L
  let eQ : fam.P I₂ ⟶ fam.P L := SubgroupFunctor.rangeFactor (fam.p I₂) (fam.p L) hle₂
  have heQ : eQ ≫ fam.p L = fam.p I₂ := SubgroupFunctor.rangeFactor_comp _ _ hle₂
  have hKL : IsIwasawaCompact (fam.p L) K := IsIwasawaCompact.of_comp e (by rw [he]; exact hK)
  exact hK.intertwiningOperator_add_parameterRestrict hK₂ hKL e he eQ heQ
    (fam.isCompatible I₂).levi hπ₂ hwz (zL ≫ (fam.l L).hom.hom) hyL
    (fam.isUnipotentRadical I₂).1.isUnipotent φ mu _ g

end Langlands.Global.WallShift

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

set_option maxHeartbeats 1000000 in
/-- **Rank-one property of the intertwining operators of wall-fixing Weyl elements.** The core
lemma `WallShift.intertwiningOperator_add_of_wall` for the standard parabolic family of `(i, ν)`,
with the reflection data `D` (`parabolicSpacesComparison`) and a standard regular parameter of
`P_{S ∪ {α}}` (`exists_standardRegularParameter`). -/
theorem standardIntertwiningWallShift : StandardIntertwiningWallShiftStatement := by
  intro F _ _ G _ _ _ T i _ ν hG hi hν D S S₂ π₂ hπ₂ ws cs hws α hα hfix K hKS hKS₂ φ hφ mu
    delta hdelta g
  classical
  have hJs (S : ArthurTruncation.StandardIndex hG hi ν) : S.roots ⊆ simpleRelativeRoots i ν :=
    fun β hβ => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp S.2 hβ)
  have hαsimple : α ∈ simpleRelativeRoots i ν :=
    (mem_simpleFinset hG hi).mp (Finset.mem_sdiff.mp hα).1
  have hαroot : α ∈ relativeRoots i := hαsimple.1.1
  -- The standard parabolic family of `(i, ν)`.
  let fam : StandardParabolicFamily F G :=
    StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  have : ∀ J, IsClosedImmersion (fam.p J).hom.hom.left :=
    fun J => (fam.isCompatible J).parabolic.isClosedSubgroup
  let IS : Langlands.Global.StandardIndex F G fam.i fam.ν := ⟨S.roots, hJs S⟩
  let IS₂ : Langlands.Global.StandardIndex F G fam.i fam.ν := ⟨S₂.roots, hJs S₂⟩
  let Lx : Langlands.Global.StandardIndex F G fam.i fam.ν :=
    ⟨insert α S.roots, Set.insert_subset_iff.mpr ⟨hαsimple, hJs S⟩⟩
  have htorus (I : Langlands.Global.StandardIndex F G fam.i fam.ν) :
      restrictToTorus F fam.i fam.ν I.val = fam.torusRestrictReal I := by
    have h : torusToParabolic F fam.i fam.ν I.val = fam.torus I ≫ fam.l I := by
      have : Mono (fam.p I) := by
        let : Mono (fam.p I).hom.hom.left := (fam.isCompatible I).parabolic.isClosedSubgroup.mono
        have hpOver : Mono (fam.p I).hom.hom := Over.mono_of_mono_left _
        exact (Grp.forget _).mono_of_mono_map (f := fam.p I) hpOver
      apply (cancel_mono (fam.p I)).mp
      exact (torusToParabolic_comp F fam.i fam.ν I.val).trans (by
        rw [Category.assoc]
        exact (fam.torus_comp I).symm)
    unfold restrictToTorus StandardParabolicFamily.torusRestrictReal
    rw [h]
    rfl
  have hrange (I : Langlands.Global.StandardIndex F G fam.i fam.ν) :
      LinearMap.range (fam.torusRestrictReal I) = corootAnnihilator fam.i D I.val := by
    rw [← htorus I]
    exact (parabolicSpacesComparison F G hG T i hi ν hν D I.val I.property).2.1
  have hcor (β : characterLattice T) (hβ : β ∈ relativeRoots i) :
      corootVector D β = (1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨β, hβ⟩ := by
    unfold corootVector
    split
    · rfl
    · contradiction
  -- A standard regular parameter of `P_L`, `L = S ∪ {α}`.
  have : IsIso (subgroupMultiplication (fam.l Lx) (fam.iU Lx)) :=
    Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication (fam.rootPresentation Lx)
      fam.connectedReductive (fam.isUnipotentRadical Lx)
  obtain ⟨πL, hπL⟩ : ∃ πL : fam.P Lx ⟶ fam.M Lx, fam.l Lx ≫ πL = 𝟙 _ :=
    ⟨leviRetraction (fam.l Lx) (fam.iU Lx) (fam.isUnipotentRadical Lx).1.isNormal,
      levi_comp_leviRetraction _ _ _⟩
  obtain ⟨lam₀, hlam₀⟩ :=
    exists_standardRegularParameter hG hi D (insert α S.roots) hν Lx.property πL hπL 0
  refine WallShift.intertwiningOperator_add_of_wall fam D hrange (I := IS) (I₂ := IS₂) (L := Lx)
    hαsimple rfl (parameterRealPart F _ lam₀) ?_ hπ₂ hws ?_ hKS hKS₂ φ hφ mu delta ?_ ?_ g
  · intro β hβ hβL
    have h := hlam₀ β hβ hβL
    rw [hcor β hβ.1.1] at h
    rw [← htorus Lx]
    exact h
  · intro mu' hmu'
    rw [← htorus IS₂, ← htorus IS]
    apply hfix mu'
    rw [hcor α hαroot]
    rw [← htorus IS] at hmu'
    exact hmu'
  · have h : pair T (restrictToTorus F i ν S.roots (parameterRealPart F _ delta))
        (corootVector D α) = 0 := by
      rw [← realParameterPairing_toCharacterDual, WallShift.realParameterPairing_realPart]
      exact (congrArg Complex.re hdelta).trans Complex.zero_re
    rw [hcor α hαroot] at h
    rw [← htorus IS]
    exact h
  · have h : pair T (restrictToTorus F i ν S.roots (AlgebraTensorModule.map Complex.imLm
        (LinearMap.id : rationalCharacters (Standard.parabolicScheme i ν S.roots) →ₗ[ℤ] _) delta))
        (corootVector D α) = 0 := by
      rw [← realParameterPairing_toCharacterDual, WallShift.realParameterPairing_imPart]
      exact (congrArg Complex.im hdelta).trans Complex.zero_im
    rw [hcor α hαroot] at h
    rw [← htorus IS]
    exact h

end Langlands.Global
