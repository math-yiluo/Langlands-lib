import Langlands.Representation.Homological.RegularResolution
import Langlands.Representation.Category.NoetherianClosure
import Langlands.Representation.Category.RenardNoetherian
import Langlands.Representation.Compact.SurjectivityProof
import Langlands.Representation.Jacquet.SmallFixedVectorGenerator
import Langlands.Topology.LocallyProfiniteProof
import Mathlib.Algebra.Homology.Augment
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-! # Bounded projective models from the Noetherian syzygy argument -/

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidAlgebra

universe u v

namespace Langlands.SmoothRep

open Jacquet

section Presentation

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- A compact-open permutation representation is projective in the ambient smooth category. -/
theorem smallFixedVectorGenerator_projective (K : OpenSubgroup H)
    [Small.{v} (H ⧸ K.toSubgroup)] (hK : IsCompact (K : Set H)) :
    Projective (smallFixedVectorGenerator.{u,v} K) where
  factors {Y Z} f q hq := by
    obtain ⟨y, hy⟩ := Compact.fixedVectorSurjectivity H Y Z Y.representation Z.representation
      Y.isSmooth Z.isSmooth K hK (hom q) ((epi_iff_surjective q).mp hq)
      (fixedVectorsMap (hom f) K.toSubgroup (smallFixedVectorUnit K))
    let g : smallFixedVectorGenerator.{u,v} K ⟶ Y := ofHom (smallFixedVectorLift K Y.representation y)
    refine ⟨g, ?_⟩
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    have h : fixedVectorsMap (hom (g ≫ q)) K.toSubgroup (smallFixedVectorUnit K) =
        fixedVectorsMap (hom f) K.toSubgroup (smallFixedVectorUnit K) := by
      apply Subtype.ext
      change hom q (smallFixedVectorLift K Y.representation y (smallFixedVectorUnit K)) = _
      rw [smallFixedVectorLift_unit]
      exact congrArg Subtype.val hy
    exact (smallFixedVectorLift_eval K Z.representation (hom (g ≫ q))).symm.trans
      ((congrArg (smallFixedVectorLift K Z.representation) h).trans
        (smallFixedVectorLift_eval K Z.representation (hom f)))

variable [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]

/-- A finite family of compact-open permutation representations suffices to cover a
finitely generated smooth representation. -/
theorem exists_epi_smallFixedVectorGenerator (X : SmoothRep.{0,u,max u v} ℂ H)
    (hX : Module.Finite ℂ[H] X.representation.asModule) :
    ∃ (I : Type (max u v)) (_ : Fintype I) (_ : DecidableEq I) (K : I → OpenSubgroup H),
      (∀ i, IsCompact (K i : Set H)) ∧
      ∃ q : directSum (fun i => smallFixedVectorGenerator.{u,max u v} (K i)) ⟶ X, Epi q := by
  classical
  obtain ⟨s, hs⟩ := hX.fg_top
  let x (i : s) : X := X.representation.asModuleEquiv i.val
  have hfix (i : s) : ∃ K : OpenSubgroup H, IsCompact (K : Set H) ∧
      x i ∈ fixedVectors X.representation K.toSubgroup := by
    obtain ⟨U, hU⟩ := X.isSmooth (x i)
    have h := (Langlands.Topology.LocallyProfiniteProof.vanDantzig H).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib
    obtain ⟨K, hK, hKU⟩ := h.2 U U.mem_nhds_one
    exact ⟨K, hK, fun k => hU ⟨k.val, hKU k.property⟩⟩
  choose K hK hx using hfix
  let P (i : s) := smallFixedVectorGenerator.{u,max u v} (K i)
  let f (i : s) : P i ⟶ X := ofHom (smallFixedVectorLift (K i) X.representation ⟨x i, hx i⟩)
  let q : directSum P ⟶ X := (directSumIsColimit P).desc (Cofan.mk X f)
  refine ⟨s, inferInstance, inferInstance, K, hK, q, (epi_iff_surjective q).mpr ?_⟩
  let F := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom q)
  suffices h : Function.Surjective F from
    X.representation.asModuleEquiv.surjective.comp
      (h.comp (directSum P).representation.asModuleEquiv.symm.surjective)
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← hs]
  apply Submodule.span_le.mpr
  intro a ha
  let i : s := ⟨a, ha⟩
  refine ⟨(directSum P).representation.asModuleEquiv.symm
    (hom (directSumι P i) (smallFixedVectorUnit (K i))), ?_⟩
  apply X.representation.asModuleEquiv.injective
  change hom (directSumι P i ≫ q) (smallFixedVectorUnit (K i)) = x i
  have hi : directSumι P i ≫ q = f i := (directSumIsColimit P).fac (Cofan.mk X f) ⟨i⟩
  rw [hi]
  exact smallFixedVectorLift_unit (K i) X.representation ⟨x i, hx i⟩

end Presentation

set_option backward.isDefEq.respectTransparency false in
/-- For an exact sequence `0 ⟶ X ⟶ J ⟶ Y ⟶ 0` with `J` injective, put `J` in
front of an injective resolution of `Y`. The resulting resolution of `X` has
the old terms in degrees one higher. -/
private theorem prepend_injective {C : Type u} [Category.{v} C] [Abelian C]
    {S : ShortComplex C} (hS : S.ShortExact) (hJ : Injective S.X₂)
    (I : InjectiveResolution S.X₃) :
    ∃ A : InjectiveResolution S.X₁, A.cocomplex.X 0 = S.X₂ ∧
      ∀ n, A.cocomplex.X (n + 1) = I.cocomplex.X n := by
  let d := S.g ≫ I.ι.f 0
  have hd : d ≫ I.cocomplex.d 0 1 = 0 := by
    simp only [d, Category.assoc, I.ι_f_zero_comp_complex_d, comp_zero]
  have hf : S.f ≫ d = 0 := by simp [d]
  have he₀ : (ShortComplex.mk _ _ hf).Exact := by
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
      (S₁ := S) (S₂ := ShortComplex.mk _ _ hf)
      { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := I.ι.f 0
        comm₂₃ := by simp [d] }).mp hS.exact
  have he₁ : (ShortComplex.mk _ _ hd).Exact := by
    have := hS.epi_g
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
      (S₁ := ShortComplex.mk _ _ hd) (S₂ := ShortComplex.mk _ _ I.ι_f_zero_comp_complex_d)
      { τ₁ := S.g, τ₂ := 𝟙 _, τ₃ := 𝟙 _
        comm₁₂ := by simp [d] }).mpr I.exact₀
  let A := CochainComplex.augment I.cocomplex d hd
  let ι := (CochainComplex.fromSingle₀Equiv A S.X₁).symm ⟨S.f, hf⟩
  have hi : ∀ n, Injective (A.X n)
    | 0 => hJ
    | n + 1 => I.injective n
  have hι : QuasiIso ι := by
    constructor
    rintro (_ | n)
    · rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨he₀, hS.mono_f⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [ι]) (by simp [A])
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
        HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
      cases n with
      | zero => exact he₁
      | succ n => exact I.exact_succ n
  exact ⟨{ cocomplex := A, injective := hi, ι := ι, quasiIso := hι }, rfl, fun _ => rfl⟩

/-- A projective dimension bound can be kept as the degree bound on a resolution
by finitely generated ambient projectives. -/
theorem exists_finiteProjectiveModel_bounded
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    (hN : Renard.IsNoetherianCategory (SmoothRep.{0,u,max u v} ℂ H))
    (X : SmoothRep.{0,u,max u v} ℂ H) (hX : Module.Finite ℂ[H] X.representation.asModule)
    (d : ℕ) (hd : HasProjectiveDimensionLE X d) :
    ∃ I : InjectiveResolution (op X),
      (∀ n, Module.Finite ℂ[H] (I.cocomplex.X n).unop.representation.asModule) ∧
      ∀ n, d < n → IsZero (I.cocomplex.X n) := by
  have noeth (Y : SmoothRep.{0,u,max u v} ℂ H) (hY : Module.Finite ℂ[H] Y.representation.asModule) :
      IsNoetherian ℂ[H] Y.representation.asModule :=
    (renardNoetherian_iff Y).mp (hN.2 Y ((renardFiniteType_iff Y).mpr hY))
  induction d generalizing X with
  | zero =>
    have : Projective X := (projective_iff_hasProjectiveDimensionLE_zero X).mpr hd
    let I := InjectiveResolution.self (op X)
    have hz (n : ℕ) (hn : 0 < n) : IsZero (I.cocomplex.X n) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 (op X) n hn.ne'
    refine ⟨I, ?_, hz⟩
    rintro (_ | n)
    · exact hX
    · have := noeth X hX
      let f : (I.cocomplex.X (n + 1)).unop ⟶ X := 0
      have := (hz _ (Nat.succ_pos n)).unop.mono f
      have := isNoetherian_of_mono f
      infer_instance
  | succ d ih =>
    obtain ⟨ι, _, _, K, hK, q, hq⟩ := exists_epi_smallFixedVectorGenerator X hX
    let P (i : ι) := smallFixedVectorGenerator.{u,max u v} (K i)
    have hP : Projective (directSum P) := by
      have : ∀ i, Projective (P i) := fun i =>
        smallFixedVectorGenerator_projective.{u,max u v} (K i) (hK i)
      let c : ColimitCocone (Discrete.functor P) := ⟨directSumCofan P, directSumIsColimit P⟩
      have : HasCoproduct P := ⟨⟨c⟩⟩
      exact Projective.of_iso (colimit.isoColimitCocone c) (inferInstance : Projective (∐ P))
    have : ∀ i, IsNoetherian ℂ[H] (P i).representation.asModule := fun i =>
      noeth _ (smallFixedVectorGenerator_finite (K i))
    have := isNoetherian_directSum P
    have := isNoetherian_of_mono (Limits.kernel.ι q)
    have hS : (ShortComplex.mk _ _ (Limits.kernel.condition q)).ShortExact :=
      { exact := ShortComplex.exact_kernel q }
    have hdim : HasProjectiveDimensionLE (Limits.kernel q) d :=
      (hS.hasProjectiveDimensionLT_X₃_iff d hP).mp hd
    obtain ⟨I, hI, hz⟩ := ih (Limits.kernel q) inferInstance hdim
    obtain ⟨A, h₀, hs⟩ := prepend_injective hS.op (Injective.projective_iff_injective_op.mp hP) I
    refine ⟨A, ?_, ?_⟩
    · rintro (_ | n)
      · rw [h₀]
        exact inferInstanceAs (Module.Finite ℂ[H] (directSum P).representation.asModule)
      · rw [hs]
        exact hI n
    · rintro (_ | n) hn
      · exact (Nat.not_lt_zero _ hn).elim
      · rw [hs]
        exact hz n (Nat.lt_of_succ_lt_succ hn)

/-- Noetherianity and finite projective dimension give a bounded projective
resolution with finite-type terms in the full smooth category. -/
theorem finiteProjectiveModelOfDimension : FiniteProjectiveModelOfDimensionStatement.{u,v} := by
  intro H _ _ _ _ _ _ hN X hX d hd
  obtain ⟨I, hI, hz⟩ := exists_finiteProjectiveModel_bounded hN X hX d hd
  exact ⟨I, d, hI, hz⟩

end Langlands.SmoothRep
