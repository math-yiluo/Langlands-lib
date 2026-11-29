import Langlands.Global.LocalWavePacketMainTermChamberStatement
import Langlands.Global.AdelicEisensteinFamilyNormalizerRepresentative
import Langlands.Global.AdelicStandardParabolicFamilyConstruction

/-! # Weyl realization of the real Weyl sets of standard parabolics -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurParabolicSpaces Langlands.Aubert.General.RationalPointFamily

section Real

variable {F : Type u} [Field F]
  {G P M Q M' : GroupScheme (Spec (CommRingCat.of F))}

/-- A change of the inverse conjugation by an inner automorphism of the source Levi does not
change the real parameter map. -/
theorem realWeylParameter_comp_innerIso_inv (l : M ⟶ P) (c : M' ⟶ M) (π' : Q ⟶ M')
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

variable {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- For a Weyl conjugation `(n, c)` from `P` to `Q` given by a point `n` of the normalizer of
the torus, the real parameter map `μ ↦ μ ∘ l ∘ c ∘ π'` is the Weyl action of the class of `n`
after restriction of characters to the torus. -/
theorem rationalCharacterRestrictReal_realWeylParameter (i : T.toGrp ⟶ G)
    [Mono i.hom.hom.left] {p : P ⟶ G} [Mono p] {l : M ⟶ P} {q : Q ⟶ G} {l' : M' ⟶ Q}
    {t : T.toGrp ⟶ M} {t' : T.toGrp ⟶ M'} {π' : Q ⟶ M'} {n : normalizerPoints i}
    {c : M' ⟶ M} (ht : t ≫ l ≫ p = i) (ht' : t' ≫ l' ≫ q = i) (hπ : l' ≫ π' = 𝟙 M')
    (hw : IsWeylConjugation p l q l' n.val c) (y : RealCharacterParameter F P) :
    rationalCharacterRestrictReal (t' ≫ l') (realWeylParameter l c π' y) =
      relativeWeylRealCharacterAction i (QuotientGroup.mk n)
        (rationalCharacterRestrictReal (t ≫ l) y) := by
  have hnorm := (isNormalizingPoint_normalizingAut i n).inv
  rw [IsNormalizingPoint, innerIso_inv_hom] at hnorm
  change i ≫ (G.innerIso n.val).inv =
    CommGroupScheme.groupHom (normalizingAut i n).inv ≫ i at hnorm
  have hcT : t' ≫ c ≫ l = CommGroupScheme.groupHom (normalizingAut i n).inv ≫ t ≫ l := by
    apply (cancel_mono p).mp
    calc
      (t' ≫ c ≫ l) ≫ p = t' ≫ l' ≫ q ≫ (G.innerIso n.val).inv := by
        simp only [Category.assoc, hw.comp_eq]
      _ = i ≫ (G.innerIso n.val).inv := by
        simpa only [Category.assoc] using
          congrArg (fun j => j ≫ (G.innerIso n.val).inv) ht'
      _ = (CommGroupScheme.groupHom (normalizingAut i n).inv ≫ t ≫ l) ≫ p := by
        simpa only [Category.assoc, ht] using hnorm
  have hcomp : (t' ≫ l') ≫ π' ≫ c ≫ l =
      CommGroupScheme.groupHom (normalizingAut i n).inv ≫ t ≫ l := by
    rw [Category.assoc, ← Category.assoc l', hπ, Category.id_comp, hcT]
  induction y using TensorProduct.inductionOn with
  | tmul s χ =>
    rw [relativeWeylRealCharacterAction_mk]
    change s ⊗ₜ[ℤ] characterRestrict (t' ≫ l') (characterRestrict (π' ≫ c ≫ l) χ) =
      s ⊗ₜ[ℤ] characterRestrict (CommGroupScheme.groupHom (normalizingAut i n).inv)
        (characterRestrict (t ≫ l) χ)
    rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, hcomp, characterRestrict_comp,
      AddMonoidHom.comp_apply]
  | add y z hy hz => simp only [map_add, hy, hz]

end Real

section Family

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- **A normalizer representative of a Weyl conjugation.** For a Weyl conjugation `(w, c)` from
the standard parabolic `P_I` to `P_J` of a family, there are a rational point `n` of the
normalizer of the maximal split torus and a Levi conjugation `c'` such that `(n, c')` is a Weyl
conjugation from `P_I` to `P_J` with the same real parameter maps, the Weyl class of `n` maps
the simple roots in `I` into `J`, and its inverse maps those in `J` into `I`. -/
theorem StandardParabolicFamily.exists_normalizer_realWeylParameter
    (fam : StandardParabolicFamily F G) (I J : StandardIndex F G fam.i fam.ν)
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : fam.M J ⟶ fam.M I}
    (hw : IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) w c) :
    ∃ (n : normalizerPoints fam.i) (c' : fam.M J ⟶ fam.M I),
      IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) n.val c' ∧
      (∀ α ∈ I.val, schemeWeylCharacterAction fam.i
        (QuotientGroup.mk n : relativeWeylGroup fam.i) α ∈ J.val) ∧
      (∀ α ∈ J.val, schemeWeylCharacterAction fam.i
        ((QuotientGroup.mk n : relativeWeylGroup fam.i)⁻¹) α ∈ I.val) ∧
      ∀ π : fam.P J ⟶ fam.M J,
        realWeylParameter (fam.l I) c' π = realWeylParameter (fam.l I) c π := by
  classical
  have hG := fam.connectedReductive
  obtain ⟨z, hn₀⟩ := fam.exists_normalizerPoints_mul_levi hw
  have hw₀ := hw.mul_right_levi z
  have : Finite (SimpleRoot fam.i fam.ν) :=
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).to_subtype
  obtain ⟨LI, hLI⟩ := fam.exists_rootSet_eq I
  obtain ⟨LJ, hLJ⟩ := fam.exists_rootSet_eq J
  have hIr : SubgroupFunctor.range (fam.l I ≫ fam.p I) =
      standardLevi fam.i fam.ν (rootSet fam.i fam.ν LI) := by
    rw [hLI]
    exact (fam.isCompatible I).levi_eq
  have hJr : SubgroupFunctor.range (fam.l J ≫ fam.p J) =
      standardLevi fam.i fam.ν (rootSet fam.i fam.ν LJ) := by
    rw [hLJ]
    exact (fam.isCompatible J).levi_eq
  obtain ⟨z', n', hn', hIJ, hJI⟩ := standardWeylRepresentative F G (fam.P I) (fam.M I) (fam.P J)
    (fam.M J) fam.T fam.i fam.ν LI LJ (fam.p I) (fam.l I) (fam.p J) (fam.l J) hG fam.maximalSplit
    fam.generic hIr hJr ⟨_, hn₀⟩ _ hw₀
  have hw₁ := hw₀.mul_right_levi z'
  rw [← hn'] at hw₁
  refine ⟨n', (c ≫ ((fam.M I).innerIso z).inv) ≫ ((fam.M I).innerIso z').inv, hw₁, ?_, ?_,
    fun π => ?_⟩
  · intro α hα
    rw [← hLJ]
    exact hIJ α (hLI ▸ hα)
  · intro α hα
    rw [← hLI]
    exact hJI α (hLJ ▸ hα)
  · rw [realWeylParameter_comp_innerIso_inv, realWeylParameter_comp_innerIso_inv]

end Family

section Standard

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
  (ν : cocharacterLattice T)

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- The factorization of the torus through `P_J` passes through the Levi `M_J`. -/
theorem torusToParabolic_eq_leviTorusHom_comp (J : Set (characterLattice T)) :
    torusToParabolic F i ν J = Standard.leviTorusHom i ν J ≫ Standard.leviToParabolic i ν J := by
  have : Mono (Standard.parabolicHom i ν J) := by
    let : Mono (Standard.parabolicHom i ν J).hom.hom.left :=
      (Standard.isClosedSubgroup_parabolicHom i ν J).mono
    have hpOver : Mono (Standard.parabolicHom i ν J).hom.hom := Over.mono_of_mono_left _
    exact (Grp.forget _).mono_of_mono_map (f := Standard.parabolicHom i ν J) hpOver
  apply (cancel_mono (Standard.parabolicHom i ν J)).mp
  rw [torusToParabolic_comp, Category.assoc, Standard.leviToParabolic_comp,
    Standard.leviTorusHom_comp]

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- For a Weyl conjugation `(n, c)` from the standard parabolic `P_J` to `P_S` given by a point
`n` of the normalizer of the maximal split torus and a retraction `π` of `P_S` onto `M_S`, the
real parameter map `σ = realWeylParameter l_J c π` is the Weyl action of the class of `n` after
restriction to the torus: `σ(μ)|_T = n · (μ|_T)`. -/
theorem restrictToTorus_realWeylParameter_of_normalizer {J S : Set (characterLattice T)}
    (π : Standard.parabolicScheme i ν S ⟶ Standard.leviScheme i ν S)
    (hπ : Standard.leviToParabolic i ν S ≫ π = 𝟙 (Standard.leviScheme i ν S))
    {n : normalizerPoints i} {c : Standard.leviScheme i ν S ⟶ Standard.leviScheme i ν J}
    (hw : IsWeylConjugation (Standard.parabolicHom i ν J) (Standard.leviToParabolic i ν J)
      (Standard.parabolicHom i ν S) (Standard.leviToParabolic i ν S) n.val c)
    (y : RealCharacterParameter F (Standard.parabolicScheme i ν J)) :
    restrictToTorus F i ν S (realWeylParameter (Standard.leviToParabolic i ν J) c π y) =
      relativeWeylRealCharacterAction i (QuotientGroup.mk n) (restrictToTorus F i ν J y) := by
  have : Mono (Standard.parabolicHom i ν J) := by
    let : Mono (Standard.parabolicHom i ν J).hom.hom.left :=
      (Standard.isClosedSubgroup_parabolicHom i ν J).mono
    have hpOver : Mono (Standard.parabolicHom i ν J).hom.hom := Over.mono_of_mono_left _
    exact (Grp.forget _).mono_of_mono_map (f := Standard.parabolicHom i ν J) hpOver
  unfold restrictToTorus
  rw [torusToParabolic_eq_leviTorusHom_comp, torusToParabolic_eq_leviTorusHom_comp]
  exact rationalCharacterRestrictReal_realWeylParameter i
    (by rw [Standard.leviToParabolic_comp, Standard.leviTorusHom_comp])
    (by rw [Standard.leviToParabolic_comp, Standard.leviTorusHom_comp]) hπ hw y

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν)

include hG hi hν in
/-- **Weyl realization of a real Weyl parameter** (Arthur 1982, p.1292: the elements of
`W(𝔞_M, 𝔞_{M₁})` are restrictions of elements of `W_0`). For a Weyl conjugation `(w, c)` from
the standard parabolic `P_J` to `P_S` and a retraction `π` of `P_S` onto `M_S`, there is an
element `u` of the relative Weyl group mapping the simple roots in `J` into `S`, whose inverse
maps those in `S` into `J`, such that the real parameter map `σ = realWeylParameter l_J c π`
is the action of `u` after restriction to the torus: `σ(μ)|_T = u · (μ|_T)`. -/
theorem exists_relativeWeyl_of_isWeylConjugation
    {J S : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν)
    (hS : S ⊆ simpleRelativeRoots i ν)
    (π : Standard.parabolicScheme i ν S ⟶ Standard.leviScheme i ν S)
    (hπ : Standard.leviToParabolic i ν S ≫ π = 𝟙 (Standard.leviScheme i ν S))
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X}
    {c : Standard.leviScheme i ν S ⟶ Standard.leviScheme i ν J}
    (hw : IsWeylConjugation (Standard.parabolicHom i ν J) (Standard.leviToParabolic i ν J)
      (Standard.parabolicHom i ν S) (Standard.leviToParabolic i ν S) w c) :
    ∃ u : relativeWeylGroup i,
      (∀ α ∈ J, relativeWeylCharacterAction i u α ∈ S) ∧
      (∀ α ∈ S, relativeWeylCharacterAction i u⁻¹ α ∈ J) ∧
      ∀ y, restrictToTorus F i ν S (realWeylParameter (Standard.leviToParabolic i ν J) c π y) =
        relativeWeylRealCharacterAction i u (restrictToTorus F i ν J y) := by
  let fam : StandardParabolicFamily F G :=
    StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  obtain ⟨n, c', hw', hJS, hSJ, hpar⟩ :=
    fam.exists_normalizer_realWeylParameter (I := ⟨J, hJ⟩) (J := ⟨S, hS⟩) hw
  let n' : normalizerPoints i := n
  let c'' : Standard.leviScheme i ν S ⟶ Standard.leviScheme i ν J := c'
  have hw'' : IsWeylConjugation (Standard.parabolicHom i ν J) (Standard.leviToParabolic i ν J)
      (Standard.parabolicHom i ν S) (Standard.leviToParabolic i ν S) n'.val c'' := hw'
  have hpar' : realWeylParameter (Standard.leviToParabolic i ν J) c'' π =
      realWeylParameter (Standard.leviToParabolic i ν J) c π := hpar π
  refine ⟨QuotientGroup.mk n', hJS, hSJ, fun y => ?_⟩
  rw [← hpar']
  exact restrictToTorus_realWeylParameter_of_normalizer i ν π hπ hw'' y

omit [NumberField F] in
include hG hi hν in
/-- **Every Weyl element matching the simple roots is realized.** If an element `u` of the
relative Weyl group maps the simple roots in `J` into `S` and its inverse maps those in `S` into
`J`, then for every retraction `π` of `P_S` onto `M_S` there is a Weyl conjugation `(w, c)` from
`P_J` to `P_S` whose real parameter map is the action of `u` after restriction to the torus. -/
theorem exists_isWeylConjugation_of_relativeWeyl
    {J S : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν)
    (hS : S ⊆ simpleRelativeRoots i ν)
    (π : Standard.parabolicScheme i ν S ⟶ Standard.leviScheme i ν S)
    (hπ : Standard.leviToParabolic i ν S ≫ π = 𝟙 (Standard.leviScheme i ν S))
    (u : relativeWeylGroup i)
    (hJS : ∀ α ∈ J, relativeWeylCharacterAction i u α ∈ S)
    (hSJ : ∀ α ∈ S, relativeWeylCharacterAction i u⁻¹ α ∈ J) :
    ∃ (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
      (c : Standard.leviScheme i ν S ⟶ Standard.leviScheme i ν J),
      IsWeylConjugation (Standard.parabolicHom i ν J) (Standard.leviToParabolic i ν J)
        (Standard.parabolicHom i ν S) (Standard.leviToParabolic i ν S) w c ∧
      ∀ y, restrictToTorus F i ν S (realWeylParameter (Standard.leviToParabolic i ν J) c π y) =
        relativeWeylRealCharacterAction i u (restrictToTorus F i ν J y) := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective u
  have himage : weylAction i n '' J = S := by
    apply Set.Subset.antisymm
    · rintro _ ⟨α, hα, rfl⟩
      exact hJS α hα
    · intro α hα
      refine ⟨relativeWeylCharacterAction i (QuotientGroup.mk n)⁻¹ α, hSJ α hα, ?_⟩
      change relativeWeylCharacterAction i (QuotientGroup.mk n)
        (relativeWeylCharacterAction i (QuotientGroup.mk n)⁻¹ α) = α
      rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
  let fam : StandardParabolicFamily F G :=
    StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  obtain ⟨c, hc⟩ := fam.exists_isWeylConjugation_of_image (K := ⟨J, hJ⟩) (K' := ⟨S, hS⟩) n himage
  let c' : Standard.leviScheme i ν S ⟶ Standard.leviScheme i ν J := c
  have hc' : IsWeylConjugation (Standard.parabolicHom i ν J) (Standard.leviToParabolic i ν J)
      (Standard.parabolicHom i ν S) (Standard.leviToParabolic i ν S) n.val c' := hc
  exact ⟨n.val, c', hc', restrictToTorus_realWeylParameter_of_normalizer i ν π hπ hc'⟩

end Standard

end Langlands.Global
