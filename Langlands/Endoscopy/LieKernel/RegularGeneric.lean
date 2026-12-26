import Langlands.Endoscopy.LieKernel.Regular
import Langlands.Analysis.Local.HaarPolynomialZeroSet
import Langlands.GroupScheme.Lie.RegularTorusSlice
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus
import Langlands.GroupScheme.Lie.SemisimpleJordanCentralizer
import Langlands.GroupScheme.Lie.AbelianLieReductiveTorus
import Langlands.GroupScheme.Lie.ElementCentralizerTorus
import Langlands.GroupScheme.Lie.TranslationJordan
import Langlands.LinearAlgebra.JordanChevalleyFunctoriality

/-! # Generic elements of the rational Lie algebra lie in a regular maximal torus -/

noncomputable section

universe u

open CategoryTheory _root_.AlgebraicGeometry Module
open scoped Matrix

namespace Langlands.Endoscopy.LieKernel.RegularGeneric

section LinearAlgebra

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- If the range and the kernel of `f` span the space, the kernel is the whole generalized
zero eigenspace. -/
theorem maxGenEigenspace_zero_le_ker (f : Module.End K M)
    (h : LinearMap.range f ⊔ LinearMap.ker f = ⊤) :
    f.maxGenEigenspace 0 ≤ LinearMap.ker f := by
  have hd : LinearMap.range f ⊓ LinearMap.ker f = ⊥ := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.ker f)
    rw [h, finrank_top, LinearMap.finrank_range_add_finrank_ker] at h1
    exact Submodule.finrank_eq_zero.mp (by omega)
  intro y hy
  rw [Module.End.mem_maxGenEigenspace] at hy
  obtain ⟨n, hn⟩ := hy
  simp only [zero_smul, sub_zero] at hn
  have key : ∀ m : ℕ, (f ^ (m + 1)) y = 0 → f y = 0 := by
    intro m
    induction m with
    | zero => intro h0; simpa using h0
    | succ m ih =>
      intro hm
      apply ih
      have hmem : (f ^ (m + 1)) y ∈ LinearMap.range f ⊓ LinearMap.ker f := by
        refine Submodule.mem_inf.mpr ⟨⟨(f ^ m) y, ?_⟩, ?_⟩
        · rw [pow_succ', Module.End.mul_apply]
        · rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ']
          exact hm
      rw [hd] at hmem
      exact (Submodule.mem_bot K).mp hmem
  rcases n with _ | n
  · rw [pow_zero, Module.End.one_apply] at hn
    rw [LinearMap.mem_ker, hn, map_zero]
  · exact key n hn

/-- If `ad x` kills its whole generalized zero eigenspace, the induced endomorphism of the
quotient by its kernel is injective, so its determinant `lieDiscriminant` is nonzero. -/
theorem lieDiscriminant_ne_zero {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (x : L) (h : (LieAlgebra.ad K L x).maxGenEigenspace 0 ≤ LinearMap.ker (LieAlgebra.ad K L x)) :
    Weighted.lieDiscriminant K x ≠ 0 := by
  unfold Weighted.lieDiscriminant
  set A := LieAlgebra.ad K L x
  set Q := (LinearMap.ker A).mapQ (LinearMap.ker A) A (by
    intro y hy
    change A y ∈ LinearMap.ker A
    rw [LinearMap.mem_ker.mp hy]
    exact Submodule.zero_mem _)
  have hinj : Function.Injective Q := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker] at hq
    rw [Submodule.Quotient.mk_eq_zero]
    apply h
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨2, ?_⟩
    rw [zero_smul, sub_zero, pow_two, Module.End.mul_apply]
    exact hq
  have hu : IsUnit Q :=
    (Module.End.isUnit_iff Q).mpr ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  exact ((LinearMap.isUnit_iff_isUnit_det Q).mp hu).ne_zero

/-- The smallest multiplicity of zero as a root of the characteristic polynomial of `φ y`. -/
def minTrailingDegree {V : Type*} [AddCommGroup V] [Module K V]
    (φ : V →ₗ[K] Module.End K M) : ℕ :=
  sInf (Set.range fun y => (φ y).charpoly.natTrailingDegree)

variable {V : Type*} [AddCommGroup V] [Module K V]

theorem minTrailingDegree_le (φ : V →ₗ[K] Module.End K M) (y : V) :
    minTrailingDegree φ ≤ (φ y).charpoly.natTrailingDegree :=
  Nat.sInf_le ⟨y, rfl⟩

/-- The characteristic coefficient in the minimal trailing degree is not identically zero. -/
theorem exists_coeff_minTrailingDegree_ne_zero (φ : V →ₗ[K] Module.End K M) :
    ∃ y, (φ y).charpoly.coeff (minTrailingDegree φ) ≠ 0 := by
  obtain ⟨y, hy⟩ := Nat.sInf_mem (Set.range_nonempty fun y : V =>
    (φ y).charpoly.natTrailingDegree)
  refine ⟨y, ?_⟩
  rw [minTrailingDegree, ← hy]
  exact mt Polynomial.trailingCoeff_eq_zero.mp (LinearMap.charpoly_monic _).ne_zero

/-- A nonzero coefficient in the minimal trailing degree is the trailing coefficient, so the
generalized zero eigenspace has the minimal dimension. -/
theorem finrank_maxGenEigenspace_eq (φ : V →ₗ[K] Module.End K M) (y : V)
    (hy : (φ y).charpoly.coeff (minTrailingDegree φ) ≠ 0) :
    finrank K ((φ y).maxGenEigenspace 0) = minTrailingDegree φ := by
  rw [LinearMap.finrank_maxGenEigenspace_zero_eq]
  exact le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hy) (minTrailingDegree_le φ y)

theorem minTrailingDegree_le_finrank (φ : V →ₗ[K] Module.End K M) (y : V) :
    minTrailingDegree φ ≤ finrank K ((φ y).maxGenEigenspace 0) := by
  rw [LinearMap.finrank_maxGenEigenspace_zero_eq]
  exact minTrailingDegree_le φ y

section Lie

variable (K) (L : Type*) [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- The smallest dimension of a generalized zero eigenspace of `ad x`, `x ∈ L`: the minimal
trailing degree of the characteristic polynomial of `ad`. -/
def adMinTrailingDegree : ℕ :=
  minTrailingDegree (LieAlgebra.ad K L : L →ₗ[K] Module.End K L)

variable {K L}

theorem finrank_maxGenEigenspace_ad_eq (x : L)
    (hx : (LieAlgebra.ad K L x).charpoly.coeff (adMinTrailingDegree K L) ≠ 0) :
    finrank K ((LieAlgebra.ad K L x).maxGenEigenspace 0) = adMinTrailingDegree K L :=
  finrank_maxGenEigenspace_eq (LieAlgebra.ad K L : L →ₗ[K] Module.End K L) x hx

theorem adMinTrailingDegree_le_finrank (x : L) :
    adMinTrailingDegree K L ≤ finrank K ((LieAlgebra.ad K L x).maxGenEigenspace 0) :=
  minTrailingDegree_le_finrank (LieAlgebra.ad K L : L →ₗ[K] Module.End K L) x

theorem exists_ad_coeff_adMinTrailingDegree_ne_zero :
    ∃ x : L, (LieAlgebra.ad K L x).charpoly.coeff (adMinTrailingDegree K L) ≠ 0 :=
  exists_coeff_minTrailingDegree_ne_zero (LieAlgebra.ad K L : L →ₗ[K] Module.End K L)

end Lie

end LinearAlgebra

section Group

open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.Endoscopy.Weighted.RationalLie
open scoped Langlands.GroupScheme.Lie.FieldLie

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- In finite coordinates the actual adjoint differential is the bracket. -/
theorem adjointDifferentialFamily_coordinates {d : ℕ} (c : FiniteCoordinates G d)
    (X Y : Space G) :
    adjointDifferentialFamily c X (c.equiv (.of (CommRingCat.of F) F) Y) =
      c.equiv (.of (CommRingCat.of F) F) (LieAlgebra.ad F (Space G) X Y) :=
  adjointDifferentialLieHom_apply_bracket c X Y

theorem adjointDifferentialFamily_pow_coordinates {d : ℕ} (c : FiniteCoordinates G d)
    (X : Space G) (n : ℕ) (Y : Space G) :
    (adjointDifferentialFamily c X ^ n) (c.equiv (.of (CommRingCat.of F) F) Y) =
      c.equiv (.of (CommRingCat.of F) F) ((LieAlgebra.ad F (Space G) X ^ n) Y) := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, adjointDifferentialFamily_coordinates, ih,
      pow_succ, Module.End.mul_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 3000 in
/-- The tangent centralizer is the kernel of the adjoint endomorphism. -/
theorem mem_elementCentralizerLie_iff (X Y : Space G) :
    Y ∈ elementCentralizerLie G X.toMul ↔ LieAlgebra.ad F (Space G) X Y = 0 := by
  let c := finiteCoordinates G
  let e := c.equiv (.of (CommRingCat.of F) F)
  rw [LieAlgebra.ad_apply]
  constructor
  · intro hY
    have h := (mem_elementCentralizerLie_iff_adjointDifferential_self c X.toMul Y.toMul).mp hY
    have hbr : adjointDifferentialFamily c X (e Y) = e ⁅X, Y⁆ :=
      adjointDifferentialLieHom_apply_bracket c X Y
    change adjointDifferentialFamily c X (e Y) = 0 at h
    rw [hbr] at h
    exact e.map_eq_zero_iff.mp h
  · exact mem_elementCentralizerLie_of_lie_eq_zero G X Y

theorem elementCentralizerLie_eq_ker (X : Space G) :
    elementCentralizerLie G X.toMul = LinearMap.ker (LieAlgebra.ad F (Space G) X) := by
  ext Y
  rw [mem_elementCentralizerLie_iff, LinearMap.mem_ker]

omit [LocallyOfFiniteType G.X.hom] in
private theorem ker_jordan_le [PerfectField F] {d : ℕ} (f : Module.End F (Fin d → F)) :
    LinearMap.ker (Langlands.LinearAlgebra.jordanSemisimplePart f) ≤ f.maxGenEigenspace 0 := by
  open Langlands.LinearAlgebra in
  obtain ⟨_, ⟨n, hn⟩, _, hcomm⟩ := jordanSemisimplePart_properties f
  intro x hx
  rw [LinearMap.mem_ker] at hx
  rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
  have he (i : ℕ) : (f ^ i) x = (jordanNilpotentPart f ^ i) x := by
    induction i with
    | zero => rw [pow_zero, pow_zero]
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      have hz := LinearMap.congr_fun (hcomm.pow_left i).symm.eq x
      rw [Module.End.mul_apply, Module.End.mul_apply, hx, map_zero] at hz
      exact (show _ = f _ - jordanSemisimplePart f _ by rw [hz, sub_zero])
  exact ⟨n, by rw [he, hn, LinearMap.zero_apply]⟩

/-- The tangent centralizer of the semisimple Jordan component of `X` lies in the generalized
zero eigenspace of `ad X`. -/
theorem elementCentralizerLie_semisimpleKernel_le [PerfectField F] (X : Space G) :
    elementCentralizerLie G (semisimpleKernel G X.toMul) ≤
      (LieAlgebra.ad F (Space G) X).maxGenEigenspace 0 := by
  let c := finiteCoordinates G
  let e := c.equiv (.of (CommRingCat.of F) F)
  intro Y hY
  have h0 := (mem_elementCentralizerLie_iff_adjointDifferential_self c
    (semisimpleKernel G X.toMul) Y.toMul).mp hY
  rw [adjointDifferentialFamily_semisimpleKernel] at h0
  have h1 := ker_jordan_le (adjointDifferentialFamily c (Additive.ofMul X.toMul)) h0
  rw [Module.End.mem_maxGenEigenspace] at h1 ⊢
  obtain ⟨n, hn⟩ := h1
  refine ⟨n, ?_⟩
  rw [zero_smul, sub_zero] at hn ⊢
  apply e.injective
  rw [map_zero, ← adjointDifferentialFamily_pow_coordinates]
  exact hn

variable [CharZero F]

set_option maxHeartbeats 1000000 in
/-- Every maximal torus contains a vector whose generalized zero eigenspace is the image of the
Lie algebra of the torus: a regular element of the adjoint slice of the torus. -/
theorem exists_maxGenEigenspace_eq_range (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.X.hom] (j : T.toGrp ⟶ G)
    (hj : IsMaximalTorus j) :
    ∃ y : Space G, (LieAlgebra.ad F (Space G) y).maxGenEigenspace 0 =
      LinearMap.range (targetMapLinear j F) := by
  have : Smooth G.X.hom := hG.smooth
  let c := finiteCoordinates G
  let e := c.equiv (.of (CommRingCat.of F) F)
  obtain ⟨p, hp, hreg⟩ := regularMaximalTorusSlice F G T j c hG hj
  obtain ⟨t, ht⟩ : ∃ t, MvPolynomial.eval t p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext (q := 0) fun x => by simpa using h x)
  obtain ⟨hsurj, hcent⟩ := hreg t ht
  let y : Space G := Additive.ofMul (torusSliceElement c j t)
  refine ⟨y, ?_⟩
  have hker : LinearMap.ker (LieAlgebra.ad F (Space G) y) =
      LinearMap.range (targetMapLinear j F) := by
    rw [← elementCentralizerLie_eq_ker]
    exact hcent
  have hyr : y ∈ LinearMap.range (targetMapLinear j F) := by
    rw [← hker, LinearMap.mem_ker, LieAlgebra.ad_apply, lie_self]
  obtain ⟨w, hw⟩ := hyr
  have hcol (s : Fin (finrank F (torusCentralizerCoordinates c j)) → F) :
      LieAlgebra.ad F (Space G) y (e.symm (torusCentralizerMatrix c j *ᵥ s)) = 0 := by
    apply e.injective
    rw [map_zero, ← adjointDifferentialFamily_coordinates, LinearEquiv.apply_symm_apply, ← hw]
    have hlin : (adjointDifferentialFamily c (targetMapLinear j F w)).comp
        (Matrix.mulVecLin (torusCentralizerMatrix c j)) = 0 := by
      ext k i
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.single_apply,
        Matrix.mulVec_single_one, LinearMap.zero_apply, Pi.zero_apply]
      exact congr_fun (adjointDifferentialFamily_torusCentralizerMatrix c j w.toMul k) i
    exact LinearMap.congr_fun hlin s
  have hsup : LinearMap.range (LieAlgebra.ad F (Space G) y) ⊔
      LinearMap.ker (LieAlgebra.ad F (Space G) y) = ⊤ := by
    rw [eq_top_iff]
    intro Z _
    obtain ⟨ξ, s, hξs⟩ := hsurj (e Z)
    have h1 : e (LieAlgebra.ad F (Space G) (Additive.ofMul ξ) y) =
        (adjointRepresentation c).tangentMatrix F ξ *ᵥ (torusCentralizerMatrix c j *ᵥ t) := by
      rw [← adjointDifferentialFamily_coordinates, adjointDifferentialFamily_apply,
        Matrix.toLin'_apply]
      exact congrArg _ (e.apply_symm_apply _)
    have hZ : Z = LieAlgebra.ad F (Space G) (Additive.ofMul ξ) y +
        e.symm (torusCentralizerMatrix c j *ᵥ s) := by
      apply e.injective
      rw [map_add, LinearEquiv.apply_symm_apply, h1, hξs]
    have hr : LieAlgebra.ad F (Space G) (Additive.ofMul ξ) y ∈
        LinearMap.range (LieAlgebra.ad F (Space G) y) := by
      have hsk : -(LieAlgebra.ad F (Space G) y (Additive.ofMul ξ)) =
          LieAlgebra.ad F (Space G) (Additive.ofMul ξ) y :=
        lie_skew (Additive.ofMul ξ) y
      exact hsk ▸ (LinearMap.range (LieAlgebra.ad F (Space G) y)).neg_mem ⟨Additive.ofMul ξ, rfl⟩
    rw [hZ]
    exact Submodule.add_mem_sup hr (LinearMap.mem_ker.mpr (hcol s))
  rw [← hker]
  apply le_antisymm (maxGenEigenspace_zero_le_ker _ hsup)
  intro Z hZ
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1, by simpa using hZ⟩

/-- A vector whose characteristic coefficient of `ad` in the minimal trailing degree is nonzero
lies in the image of the Lie algebra of a maximal torus. That image is both the kernel and the
generalized zero eigenspace of its adjoint endomorphism. -/
theorem exists_maximalTorus_of_coeff_ne_zero (hG : IsConnectedReductive G) (X : Space G)
    (hX : (LieAlgebra.ad F (Space G) X).charpoly.coeff (adMinTrailingDegree F (Space G)) ≠ 0) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom T.X.hom)
      (j : T.toGrp ⟶ G), IsMaximalTorus j ∧
      X ∈ LinearMap.range (targetMapLinear j F) ∧
      LinearMap.ker (LieAlgebra.ad F (Space G) X) = LinearMap.range (targetMapLinear j F) ∧
      (LieAlgebra.ad F (Space G) X).maxGenEigenspace 0 =
        LinearMap.range (targetMapLinear j F) := by
  have : Smooth G.X.hom := hG.smooth
  let c := finiteCoordinates G
  let xs := semisimpleKernel G X.toMul
  obtain ⟨T, j, hj, hT⟩ := exists_isMaximalTorus_forall_tangent_of_pairwise 1 G [xs] rfl
    (by simpa [xs] using isSemisimpleElement_semisimpleKernel G X.toMul) (by simp)
  obtain ⟨s, hs⟩ := hT xs List.mem_cons_self
  have : IsAffineHom T.X.hom := hj.2.1.isAffineHom
  have : Mono j.hom.hom := hj.2.1.mono_overHom
  have hle1 : LinearMap.range (targetMapLinear j F) ≤ elementCentralizerLie G xs := by
    rintro _ ⟨v, rfl⟩
    rw [← hs]
    exact range_le_elementCentralizer_target j s _
      (SubgroupFunctor.mem_range.mpr ⟨v.toMul.val, rfl⟩)
  have hle2 := elementCentralizerLie_semisimpleKernel_le (G := G) X
  obtain ⟨y, hy⟩ := exists_maxGenEigenspace_eq_range hG j hj
  have hdim : finrank F ((LieAlgebra.ad F (Space G) X).maxGenEigenspace 0) ≤
      finrank F (LinearMap.range (targetMapLinear j F)) := by
    rw [finrank_maxGenEigenspace_ad_eq X hX, ← hy]
    exact adMinTrailingDegree_le_finrank y
  have heq : LinearMap.range (targetMapLinear j F) =
      (LieAlgebra.ad F (Space G) X).maxGenEigenspace 0 :=
    Submodule.eq_of_le_of_finrank_le (hle1.trans hle2) hdim
  have hXr : X ∈ LinearMap.range (targetMapLinear j F) := by
    rw [heq]
    exact hle2 (mem_elementCentralizerLie_semisimpleKernel c X.toMul)
  obtain ⟨v, hv⟩ := hXr
  have hker1 : LinearMap.range (targetMapLinear j F) ≤
      LinearMap.ker (LieAlgebra.ad F (Space G) X) := by
    rw [← elementCentralizerLie_eq_ker]
    rintro _ ⟨w, rfl⟩
    rw [← hv]
    exact range_le_elementCentralizer_target j v.toMul _
      (SubgroupFunctor.mem_range.mpr ⟨w.toMul.val, rfl⟩)
  have hker2 : LinearMap.ker (LieAlgebra.ad F (Space G) X) ≤
      (LieAlgebra.ad F (Space G) X).maxGenEigenspace 0 := by
    intro Z hZ
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨1, by simpa using hZ⟩
  exact ⟨T, inferInstance, j, hj, ⟨v, hv⟩, le_antisymm (hker2.trans heq.symm.le) hker1, heq.symm⟩

end Group

section Measure

open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.Endoscopy.Weighted.RationalLie
open MeasureTheory
open scoped Langlands.GroupScheme.Lie.FieldLie Langlands.Endoscopy.LieKernel.Instances

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- For every additive Haar measure on the rational Lie algebra, almost every element has a
nonzero characteristic coefficient of `ad` in the minimal trailing degree. -/
theorem ae_coeff_adMinTrailingDegree_ne_zero (dX : Measure (Space G)) [dX.IsAddHaarMeasure] :
    ∀ᵐ x ∂dX,
      (LieAlgebra.ad F (Space G) x).charpoly.coeff (adMinTrailingDegree F (Space G)) ≠ 0 := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  exact Langlands.Analysis.ae_charpoly_coeff_ne_zero
    (LieAlgebra.ad F (Space G) : Space G →ₗ[F] Module.End F (Space G)) _
    exists_ad_coeff_adMinTrailingDegree_ne_zero dX

/-- For every additive Haar measure on the rational Lie algebra of a connected reductive group
over a nonarchimedean local field of characteristic zero, almost every element `x` has nonzero
`lieDiscriminant` and lies in the image of the Lie algebra of a maximal torus, which is the whole
tangent centralizer of `x`. -/
theorem ae_exists_maximalTorus [CharZero F] (hG : IsConnectedReductive G)
    (dX : Measure (Space G)) [dX.IsAddHaarMeasure] :
    ∀ᵐ x ∂dX, Weighted.lieDiscriminant F x ≠ 0 ∧
      ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom T.X.hom)
        (j : T.toGrp ⟶ G), IsMaximalTorus j ∧ x ∈ LinearMap.range (targetMapLinear j F) ∧
          elementCentralizerLie G x.toMul = LinearMap.range (targetMapLinear j F) := by
  filter_upwards [ae_coeff_adMinTrailingDegree_ne_zero dX] with x hx
  obtain ⟨T, hT, j, hj, hxr, hker, hgen⟩ := exists_maximalTorus_of_coeff_ne_zero hG x hx
  refine ⟨lieDiscriminant_ne_zero x (hgen.trans hker.symm).le, T, hT, j, hj, hxr, ?_⟩
  rw [elementCentralizerLie_eq_ker, hker]

end Measure

end Langlands.Endoscopy.LieKernel.RegularGeneric
