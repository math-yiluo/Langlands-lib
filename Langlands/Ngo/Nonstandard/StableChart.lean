import Langlands.Ngo.Nonstandard.StableSupport

/-! # Invariant subobjects on open charts of the good base -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

universe u v w
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable {ℓ : ℕ} [Fact ℓ.Prime] {U : Scheme.{u}}

section

variable {K : Type u} [Field K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {S : Over (Spec (.of K))} [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    {Γ : Type v} [CommGroup Γ]

private theorem scalar_one (A : Db ℓ S.left) : supportScalar ℓ S A 1 = 𝟙 A := by
  have h : fiberScalar ℓ S 1 = 𝟙 _ := by
    unfold fiberScalar
    dsimp only
    rw [map_one, End.one_asHom, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
  rw [supportScalar, h, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

/-- An invariant inclusion on the open factors through the restriction of
an ambient trivial-character piece. Use the left adjoint on perverse hearts
so that the universal property is needed only on the ambient scheme. -/
theorem fullSupport_of_invariant (hK : IsFiniteOrGeometric K)
    (j : U ⟶ S.left) [IsOpenImmersion j] (hj : PreservesHeart ℓ j)
    {H : Db ℓ S.left ⥤ Heart ℓ S.left} {A : Db ℓ S.left} {ρ : Γ →* End (H.obj A)}
    {B : Heart ℓ S.left} (piece : IsCharacterPiece ℓ S 1 H A ρ B)
    (full : FullSupportMeeting j B) {T : Heart ℓ U}
    (i : T ⟶ (restrictHeart ℓ j hj).obj (H.obj A)) [Mono i]
    (fix : ∀ g, i ≫ (restrictHeart ℓ j hj).map (ρ g).asHom = i) : FullSupportFactors T := by
  have hne : ringChar K ≠ ℓ := Fact.out
  obtain ⟨_, _, _, L, _, adj, _⟩ := openIntermediate K hK ℓ hne S.left U S.hom j
  let J := restrictHeart ℓ j hj
  obtain ⟨r, _, hr⟩ := piece
  obtain ⟨t, ht⟩ := hr (L.obj T) ((adj.homEquiv T _).symm i) (by
    intro g
    simp only [MonoidHom.one_apply, Units.val_one, scalar_one, CategoryTheory.Functor.map_id,
      Category.comp_id, ← adj.homEquiv_naturality_right_symm, fix])
  have fac : (adj.homEquiv T B) t ≫ J.map r.i = i := by
    rw [← adj.homEquiv_naturality_right, ht, Equiv.apply_symm_apply]
  have : Mono ((adj.homEquiv T B) t) := mono_of_mono_fac fac
  have hB := full.restrict K hK hne S.hom j hj (finiteLength K hK ℓ hne S.left S.hom)
  intro E P a b ha hb hP
  exact hB E P (a ≫ (adj.homEquiv T B) t) b inferInstance hb hP

end

attribute [local instance] PerverseAction.group PerverseAction.finite

/-- A graded family on an open chart embeds invariantly into the perverse
cohomology of an ambient geometric direct image in the same degrees. The
finite field of definition of the ambient model may depend on the chart. -/
def HasStableChart (T : ℤ → Heart ℓ U) : Prop :=
  ∃ (k : Type u) (_ : Field k) (_ : Fintype k) (_ : Fact (ringChar k ≠ ℓ))
    (X : Over (Spec (.of k))) (_ : LocallyOfFiniteType X.hom) (_ : QuasiCompact X.hom)
    (_ : IsSeparated X.hom) (_ : IrreducibleSpace (geometricFiberOver X).left)
    (D : PerverseAction.{u,v} ℓ X) (j : U ⟶ (geometricFiberOver X).left)
    (_ : IsOpenImmersion j) (hj : PreservesHeart ℓ j)
    (h : HasMiddleCut ℓ (geometricFiberOver X).left 0),
    D.HasStableSupportGeometry j ∧ ∀ n,
      ∃ i : T n ⟶ (restrictHeart ℓ j hj).obj
        ((perverseCohomology ℓ (geometricFiberOver X).left h n).obj D.geometricTotal),
        Mono i ∧ ∀ g, i ≫ (restrictHeart ℓ j hj).map (D.geometricAction h n g).asHom = i

/-- An arithmetic stable family on the ambient base supplies the chart
test for any family identified with its geometric restriction. -/
theorem HasStableChart.of_stable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [IrreducibleSpace (geometricFiberOver X).left]
    {D : PerverseAction.{u,v} ℓ X} {B : ℤ → Heart ℓ X.left} (hB : D.Stable B)
    (j : U ⟶ (geometricFiberOver X).left) [IsOpenImmersion j] (hj : PreservesHeart ℓ j)
    (geom : D.HasStableSupportGeometry j) {T : ℤ → Heart ℓ U}
    (e : ∀ n, Nonempty (T n ≅ (restrictHeart ℓ j hj).obj
      (PerverseAction.geometricGrade (X := X) (B n)))) : HasStableChart.{u,v} T := by
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  obtain ⟨h, _⟩ := id geom
  refine ⟨k, inferInstance, inferInstance, inferInstance, X, inferInstance, inferInstance,
    inferInstance, inferInstance, D, j, inferInstance, hj, h, geom, ?_⟩
  intro n
  obtain ⟨f⟩ := e n
  obtain ⟨r, hr, _⟩ := hB.characterPiece h n
  let J := restrictHeart ℓ j hj
  refine ⟨f.hom ≫ J.map r.i, inferInstance, ?_⟩
  intro g
  have hfix := hr g
  simp only [MonoidHom.one_apply, Units.val_one, scalar_one, CategoryTheory.Functor.map_id,
    Category.comp_id] at hfix
  rw [Category.assoc, ← J.map_comp, hfix]

/-- The local invariance test suffices without descent of the averaged
projector to the chart's finite field of definition. -/
theorem HasStableChart.fullSupport {T : ℤ → Heart ℓ U} (chart : HasStableChart.{u,v} T)
    (avg : CharacterAverageStatement.{u,v}) (symm : CharacterSymmetryStatement.{u,v})
    (supp : StableSupportMeetingStatement.{u,v}) (n : ℤ) : FullSupportFactors (T n) := by
  obtain ⟨k, _, _, _, X, _, _, _, _, D, j, _, hj, h, geom, inc⟩ := chart
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have hE : IsFiniteOrGeometric (AlgebraicClosure k) :=
    .inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩
  let S := geometricFiberOver X
  let A := D.geometricTotal
  let := Fintype.ofFinite D.Γ
  obtain ⟨_, s, d, Δ, φ, τ, hdim, hΔ, hceil, hrefl, hφ, hτ, test⟩ := geom
  obtain ⟨C, r, m, he, real⟩ := avg ℓ _ hE S h D.Γ 1 A d φ (D.geometricAction h) τ hφ hτ
  obtain ⟨hsplit, htop, hgeo⟩ := test C r m he real
  have hs := symm ℓ _ S h D.Γ 1 A C s d (D.geometricAction h) τ hrefl real
  have full := supp ℓ _ hE S h D.Γ A C s d Δ (D.geometricAction h) τ real hdim hsplit hs hceil
    n _ _ (real.2.1 n) real.2.2 htop U j hΔ (hgeo n)
  obtain ⟨i, hi, fix⟩ := inc n
  exact fullSupport_of_invariant hE j hj (real.2.1 n) full i fix

namespace SupportCover

attribute [local instance] lft qc goodOpen

/-- Compare the two presentations of each member of the cover. Its
invariant embedding may use a different ambient base from `D.Z i`. -/
theorem hasSupportedLift_of_charts {E : Type u} [Field E] {X : Scheme.{u}} {j : U ⟶ X}
    (D : SupportCover.{u,w} ℓ E j) (hE : IsFiniteOrGeometric E) (hne : ringChar E ≠ ℓ)
    (dense : ∀ i, DenseRange (D.g i).base)
    (avg : CharacterAverageStatement.{u,v}) (symm : CharacterSymmetryStatement.{u,v})
    (supp : StableSupportMeetingStatement.{u,v}) {K : ℤ → Heart ℓ X}
    (charts : ∀ i, HasStableChart.{u,v} (fun n => (restrictHeart ℓ (D.p i) (D.hp i)).obj (K n)))
    (n : ℤ) : D.HasSupportedLift (K n) := by
  intro i
  obtain ⟨hg, I, hi, _⟩ := openIntermediate E hE ℓ hne (D.Z i) (D.Y i) (D.b i) (D.g i)
  let T := (restrictHeart ℓ (D.p i) (D.hp i)).obj (K n)
  let e := (Classical.choice hi.1).app T
  refine ⟨hg, I.obj T, ?_, ⟨e⟩⟩
  apply (fullSupportMeeting_iff E hE hne (D.b i) (D.g i) hg (dense i)
    (finiteLength E hE ℓ hne (D.Z i) (D.b i))).mpr
  exact ((charts i).fullSupport avg symm supp n).of_iso e.symm

end SupportCover

end Langlands.Ngo.Nonstandard
