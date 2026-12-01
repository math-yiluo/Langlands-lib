/-
The proof of `eq_zero_of_support_finite_lowerStar_of_isLisse` is adapted from the proof of
`AlgebraicGeometry.WeilSheaf.LisseOnDenseOpen.eq_zero_of_support_finite` in weil-conjectures,
`WeilConjectures/DeligneLaumon/AffineLine/Punctual.lean` at commit
a25955cde4f85f67bef3149a6efc3efe20c22132, Copyright (c) 2026 Claude, released under the Apache 2.0
license. Modified in Langlands-lib, 30 November 2026: the affine line is replaced by an
irreducible scheme `X` locally of finite type over `k₀` whose generic point is not in
`X.finitePoints`, and the generic point of the geometric line by a generization of the given point
lying over the generic point of `X`, which exists as the projection of the geometric fibre is
flat.
-/
import Langlands.MathlibBase
import WeilConjectures.WeilSheaf.SupportUpperStar
import WeilConjectures.WeilSheaf.OpenImmersion
import WeilConjectures.WeilSheaf.UpperStarLowerStarAdjunction
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseDenseOpen

/-!
# Punctual subsheaves of the extensions of a lisse Weil sheaf

Let `X` be an irreducible scheme, locally of finite type over a finite field `k₀`, whose generic
point has infinite residue field, `j : U → X` a quasi-compact open immersion over `k₀` and `M` a
lisse Weil sheaf on `U`.
Every morphism from a Weil sheaf of finite support on `X` to the direct image `j_* M` vanishes,
and so does every morphism to the extension by zero `j_! M`; in particular `j_! M` has no
nonzero subsheaf of finite support.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry.ProEtale

namespace Langlands.Henniart.Laumon

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {U X : Scheme.{u}} [U.Over (Spec (CommRingCat.of k₀))] [X.Over (Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))]
  (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (CommRingCat.of k₀))]

/-- **A direct image of a lisse sheaf has no punctual subsheaf.** Let `X` be irreducible, locally
of finite type over `k₀`, with generic point not a closed point with finite residue field, and
`j : U → X` a quasi-compact open immersion. Every morphism from a Weil sheaf `G` of finite
support on `X` to the direct image `j_* M` of a lisse Weil sheaf `M` on `U` vanishes. -/
theorem eq_zero_of_support_finite_lowerStar_of_isLisse [IrreducibleSpace X]
    (hX : genericPoint X ∉ X.finitePoints) {M : WeilSheaf k₀ l U} (hM : M.IsLisse)
    {G : WeilSheaf k₀ l X} (hG : G.support.Finite) (i : G ⟶ (WeilSheaf.lowerStar j).obj M) :
    i = 0 := by
  classical
  set S : Set X := ⋃ x ∈ G.support, {x.1} with hS
  have hSc : IsClosed S :=
    hG.isClosed_biUnion fun x _ ↦ X.isClosed_singleton_of_mem_finitePoints x.2
  let V₀ : X.Opens := ⟨Sᶜ, hSc.isOpen_compl⟩
  -- `G` vanishes on `V₀`
  have hz : IsZero ((WeilSheaf.upperStar V₀.ι).obj G) := by
    refine WeilSheaf.isZero_upperStar_of_forall_notMem_support V₀.ι G fun y hy ↦ ?_
    have hV : V₀.ι.base y.1 ∈ (V₀ : Set X) := by
      exact y.1.2
    exact hV (Set.mem_biUnion hy rfl)
  set jb := Scheme.Hom.geometricFiberMap j (comp_over j (Spec (CommRingCat.of k₀)))
  set gb := Scheme.Hom.geometricFiberMap V₀.ι (comp_over V₀.ι (Spec (CommRingCat.of k₀)))
  have hflat : Flat (X ↘ Spec (CommRingCat.of k₀)).geometricFiberProj := by
    have : Flat (Scheme.specAlgebraicClosure k₀).hom :=
      (Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance) :
        Flat (Spec.map (CommRingCat.ofHom (algebraMap k₀ (AlgebraicClosure k₀)))))
    exact inferInstanceAs (Flat (pullback.fst _ _))
  set prX := (X ↘ Spec (CommRingCat.of k₀)).geometricFiberProj
  -- the generic point of `X` lies in `V₀`
  have hη : genericPoint X ∈ (V₀ : Set X) := by
    intro hS
    obtain ⟨x, -, hxe⟩ := Set.mem_iUnion₂.1 hS
    rw [Set.mem_singleton_iff] at hxe
    exact hX (hxe ▸ x.2)
  -- every point of `Ū` specializes from a point of `Ū ∩ V̄₀`
  have hgen : ∀ y, ∃ p : (Limits.pullback jb gb : Scheme.{u}),
      (pullback.fst jb gb).base p ⤳ y := by
    intro y
    obtain ⟨y', hy', hy'η⟩ := Flat.generalizingMap prX
      ((genericPoint_spec X).specializes (Set.mem_univ (prX.base (jb.base y))))
    obtain ⟨η, hη'⟩ : y' ∈ Set.range jb.base :=
      hy'.mem_open jb.isOpenEmbedding.isOpen_range ⟨y, rfl⟩
    obtain ⟨v, hv1, -⟩ := Scheme.exists_preimage_of_isPullback
      (Scheme.Hom.isPullback_geometricFiberMap V₀.ι (comp_over V₀.ι _))
      y' ⟨_, hη⟩ (by rw [Scheme.Opens.ι_apply, hy'η])
    obtain ⟨p, hp1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := jb) (g := gb) η v
      (hη'.trans hv1.symm)
    refine ⟨p, ?_⟩
    rw [hp1]
    rw [← hη'] at hy'
    exact jb.isOpenEmbedding.isInducing.specializes_iff.1 hy'
  -- the adjoint morphism `j̄^* G ⟶ M` vanishes
  have hcar : IsZero ((gb)^*ᵃ[l].obj G.obj.carrier) := WeilSheaf.isZero_iff_isZero_carrier.1 hz
  let adj := ProEtale.adicUpperStarLowerStarAdjunction l jb
  let φ := (adj.homEquiv _ _).symm i.hom.hom.f
  have hφ : (pullback.fst jb gb)^*ᵃ[l].map φ = 0 :=
    ((Functor.map_isZero ((pullback.snd jb gb)^*ᵃ[l]) hcar).of_iso
      ((ProEtale.adicUpperStarCompIso l (pullback.condition (f := jb) (g := gb))).app
        G.obj.carrier)).eq_of_src _ _
  have hφ0 : φ = 0 :=
    ProEtale.IsAdicLisseSheaf.eq_zero_of_adicUpperStar_map_eq_zero _ hgen hM φ hφ
  have hf : i.hom.hom.f = 0 := by
    rw [← (adj.homEquiv _ _).apply_symm_apply i.hom.hom.f]
    change adj.homEquiv _ _ φ = 0
    rw [hφ0, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  exact ObjectProperty.hom_ext _ <| ObjectProperty.hom_ext _ <| Endofunctor.Algebra.Hom.ext hf

/-- **An extension by zero of a lisse sheaf has no punctual subsheaf**, morphism form: under the
hypotheses of `eq_zero_of_support_finite_lowerStar_of_isLisse`, every morphism from a Weil sheaf
of finite support on `X` to `j_! M` vanishes, its composite with the monomorphism
`j_! M ⟶ j_* M` vanishing. -/
theorem eq_zero_of_support_finite_extensionByZero_of_isLisse [IrreducibleSpace X]
    (hX : genericPoint X ∉ X.finitePoints) {M : WeilSheaf k₀ l U} (hM : M.IsLisse)
    {G : WeilSheaf k₀ l X} (hG : G.support.Finite)
    (i : G ⟶ (WeilSheaf.extensionByZero j).obj M) : i = 0 := by
  rw [← cancel_mono ((WeilSheaf.extensionByZeroToDirectImage j).app M), zero_comp]
  exact eq_zero_of_support_finite_lowerStar_of_isLisse j hX hM hG _

/-- **An extension by zero of a lisse sheaf has no punctual subsheaf**: under the hypotheses of
`eq_zero_of_support_finite_lowerStar_of_isLisse`, a subsheaf of finite support of `j_! M` is
zero. -/
theorem isZero_of_mono_extensionByZero_of_isLisse [IrreducibleSpace X]
    (hX : genericPoint X ∉ X.finitePoints) {M : WeilSheaf k₀ l U} (hM : M.IsLisse)
    {G : WeilSheaf k₀ l X} (i : G ⟶ (WeilSheaf.extensionByZero j).obj M) [Mono i]
    (hG : G.support.Finite) : IsZero G :=
  IsZero.of_mono_eq_zero i (eq_zero_of_support_finite_extensionByZero_of_isLisse j hX hM hG i)

end Langlands.Henniart.Laumon
