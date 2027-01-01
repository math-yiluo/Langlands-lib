import Langlands.Stabilization.Descent.ParticularInclusion
import Langlands.Stabilization.Descent.DescentOuterProof
import Langlands.Endoscopy.Data.LocalizationOut
import Langlands.AlgebraicGeometry.PointTopology.CompleteFieldWeilRestrictionTopology
import Langlands.Global.AdelicSpaceLocalFields

/-! # Inclusion of the full fixed datum of MW VII.9.7 -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 2500000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme StableCorrespondence GeometricCoefficients
open Endoscopy.Data Endoscopy.Parameter Endoscopy.SimultaneousTransfer
open Endoscopy.MW Endoscopy.MW.CentralFibre Endoscopy.MW.SpaceNorm
open Elliptic.QuasiSplitRealization GroupScheme.GaloisPointComparison

universe u
namespace ParticularInclusion

attribute [local instance] affine smooth geometricAffine

section Field

variable {k : Type} [Field k] [CharZero k] {W : Type} [Group W] [TopologicalSpace W]
  {A : Space k} {ρ : W →ₜ* Gal(AlgebraicClosure k/k)}
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
  {B : Source A ρ D} {T : Target B}

private theorem square (hp : B.Pinned) (hs : T.Strict) : ∀ σ, GaloisSquare T.N σ := by
  intro σ
  refine ⟨1, 1, 1, hp.1 σ, ?_, ?_⟩
  · exact (Endoscopy.TwistedSpace.centralizer _ _).one_mem
  · simpa only [one_mul, inv_one, mul_one] using hs σ

private theorem graph (hs : T.Strict) : GraphDescends T.N 1 1 := by
  have forward : ∀ σ a b, TorusGraph T.N 1 1 a b →
      TorusGraph T.N 1 1 (rationalConjugate k (AlgebraicClosure k) A.group σ a)
        (rationalConjugate k (AlgebraicClosure k) T.H σ b) := by
    simp only [TorusGraph, one_mul, inv_one, mul_one]
    rintro σ _ _ ⟨t, rfl, rfl⟩
    exact hs σ t
  intro σ x y
  refine ⟨forward σ x y, fun h => ?_⟩
  simpa only [← rationalConjugate_mul, inv_mul_cancel, rationalConjugate_one] using
    forward σ⁻¹ _ _ h

/-- The rational marked origin defines a fixed point and a diagram at torus coordinate one. -/
private theorem marked (hp : B.Pinned) (hs : T.Strict)
    (U : EndoscopicSpace T.N.P A.twist T.H) {ξ} (hi : U.IsInduced ξ) :
    ∃ δ p, Diagram T.N U δ p := by
  obtain ⟨hc, p, e, he⟩ := hp
  have fixed : ∀ σ, U.descent σ (U.pair 1 (classOf e)) = U.pair 1 (classOf e) := by
    intro σ
    obtain ⟨f, hf, hσ⟩ := hi.2.2.1 σ 1 (hc σ) e
    have hrat : rationalConjugate k (AlgebraicClosure k) A.group σ e.val = e.val := by
      rw [he]
      apply (baseChangeCoeffEquiv k (AlgebraicClosure k) A.group).injective
      rw [baseChangeCoeffEquiv_rationalConjugate, baseChangeCoeffEquiv_rationalExtend,
        GaloisPoint.conjugate_extend]
    have hfe : f = e := by
      apply Subtype.ext
      simpa only [Function.comp_apply, adjustPoint, hrat, map_one, inv_one, one_mul, mul_one]
        using hf
    rw [hi.2.2.2.2.2.1, map_one, hσ, hfe]
  refine ⟨⟨_, fixed⟩, p, 1, 1, ⟨e, 1, ?_, ?_⟩, graph hs⟩
  · rw [map_one, one_mul, Endoscopy.TwistedSpace.conj, inv_one,
      Endoscopy.TwistedSpace.one_left, Endoscopy.TwistedSpace.right_one, he]
  · rw [map_one, map_one, Endoscopy.TwistedSpace.conj, inv_one,
      Endoscopy.TwistedSpace.one_left, Endoscopy.TwistedSpace.right_one]

private theorem realize (roots : MatrixRootsStatement) (gal : NormGaloisStatement.{0})
    (hp : B.Pinned) (hs : T.Strict) :
    T.Realizes fun U => (∃ δ p, Diagram T.N U δ p) ∧ ∃ R, U.Restricts R := by
  have hr := roots.2 B.C B.datum T.d T.S T.M T.image
  obtain ⟨ξ, U, _, hξ, hi, _, _, _, _, hfix⟩ :=
    (gal A.twist (Iso.refl _) T.N (square hp hs)).2 hr
  obtain ⟨δ, p, hd⟩ := marked hp hs U hi
  exact ⟨ξ, U, hξ, hi, ⟨δ, p, hd⟩, hfix.mp ⟨δ⟩⟩

end Field

section Local

open Langlands.AlgebraicGeometry.PointTopology

private theorem regular (approx : DiagramApproximationStatement.{0})
    {k : Type} [field : Field k] [CharZero k]
    (norm : ∃ m : NontriviallyNormedField k, m.toField = field)
    {W : Type} [Group W] [TopologicalSpace W]
    {A : Space k} {ρ : W →ₜ* Gal(AlgebraicClosure k/k)}
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    {B : Source A ρ D} {T : Target B} (ho : FiniteGeometricOuterOrder A.twist)
    (hr : T.Realizes fun U => (∃ δ p, Diagram T.N U δ p) ∧ ∃ R, U.Restricts R) :
    T.Realizes (Relevant T.N) := by
  obtain ⟨m, rfl⟩ := norm
  obtain ⟨ξ, U, hξ, hi, ⟨δ, p, hd⟩, R, hR⟩ := hr
  refine ⟨ξ, U, hξ, hi, ?_⟩
  let := isAffine_of_isAffineHom A.group.X.hom
  let := isAffine_of_isAffineHom T.H.X.hom
  let := rationalPointTopology k T.H.X
  let := rationalPointTopology k A.group.X
  have hd' : Diagram T.N U (R.chart δ 1) p := by
    rw [show R.chart δ 1 = δ from R.one_left δ]
    exact hd
  have h := approx T.N U ho hξ hi R hR δ 1 p hd'
  obtain ⟨z, hz⟩ := (Set.nonempty_of_mem h).of_closure
  exact ⟨(R.chart δ z.1, z.2), hz⟩

end Local

section Inner

variable {S T U : Scheme.{u}} {G : GroupScheme S}

private def IsInnerMap (f : G ⟶ G) : Prop :=
  ∃ p : Over.mk (𝟙 S) ⟶ G.X, f = (G.innerIso p).hom

private theorem inner_transport {H : GroupScheme S} (j : G ≅ H)
    {f : G ⟶ G} {g : H ⟶ H} (he : f ≫ j.hom = j.hom ≫ g) (hf : IsInnerMap f) :
    IsInnerMap g := by
  obtain ⟨p, rfl⟩ := hf
  exact ⟨p ≫ j.hom.hom.hom, (cancel_epi j.hom).mp
    (he.symm.trans (innerIso_hom_comp j.hom p))⟩

set_option synthInstance.maxHeartbeats 120000 in
private theorem inner_comp (a : T ⟶ S) (b : U ⟶ T) (f : G ⟶ G) :
    IsInnerMap ((GroupScheme.baseChange (b ≫ a)).map f) ↔
      IsInnerMap ((GroupScheme.baseChange b).map ((GroupScheme.baseChange a).map f)) := by
  let j := ((Functor.mapGrpNatIso (Over.pullbackComp b a)) ≪≫ Functor.mapGrpCompIso)
  exact ⟨inner_transport (j.app G) (j.hom.naturality f),
    inner_transport (j.symm.app G) (j.inv.naturality f)⟩

private theorem map_iterate (b : T ⟶ S) (α : G ≅ G) (n : ℕ) :
    let B := GroupScheme.baseChange b
    B.map ((fun a : G ≅ G => a ≪≫ α)^[n] (Iso.refl G)).hom =
      ((fun a : B.obj G ≅ B.obj G => a ≪≫ B.mapIso α)^[n] (Iso.refl _)).hom := by
  intro B
  induction n with
  | zero => exact B.map_id G
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Iso.trans_hom, Iso.trans_hom, Functor.map_comp, ih]
    rfl

private theorem inner_extend (a : T ⟶ S) (b : U ⟶ T) (f : G ⟶ G)
    (h : IsInnerMap ((GroupScheme.baseChange a).map f)) :
    IsInnerMap ((GroupScheme.baseChange (b ≫ a)).map f) := by
  obtain ⟨p, hp⟩ := h
  apply (inner_comp a b f).mpr
  rw [hp]
  exact ⟨_, baseChange_innerIso_hom b p⟩

end Inner

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {X : GeometricCoefficients.Triplet F} {D : X.Datum}

private theorem completion_norm (F : Type) [Field F] [NumberField F] (v : Place F) :
    ∃ m : NontriviallyNormedField (Geometric.AtPlace F v),
      m.toField = Geometric.AtPlace.field F v := by
  cases v with
  | inl w =>
    exact ⟨Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w, rfl⟩
  | inr w => exact ⟨AdelicSpaceLocalFields.normedField _ F w, rfl⟩

/-- Transport the global inner power along the given embedding of algebraic closures. -/
private theorem local_order (X : GeometricCoefficients.Triplet F) (v : Place F) :
    FiniteGeometricOuterOrder (atCompletion X.space v).twist := by
  let K := Geometric.AtPlace F v
  let b : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶
      Spec (CommRingCat.of (AlgebraicClosure F)) := (X.base.G.localization v).closure.embed.left
  let d := Spec.algebraMap F K
  have e : b ≫ toAlgebraicClosure F = toAlgebraicClosure K ≫ d :=
    Over.w (X.base.G.localization v).closure.embed
  obtain ⟨n, hn, p, hp⟩ := X.outerOrder
  let f := ((fun a : X.group.G ≅ X.group.G => a ≪≫ X.twist)^[n] (Iso.refl _)).hom
  have hf : IsInnerMap ((GroupScheme.baseChange (toAlgebraicClosure F)).map f) :=
    ⟨p, (map_iterate _ X.twist n).trans (congrArg Iso.hom hp)⟩
  have he := inner_extend _ b f hf
  rw [e, inner_comp] at he
  obtain ⟨q, hq⟩ := he
  refine ⟨n, hn, q, Iso.ext ?_⟩
  unfold f at hq
  rw [map_iterate, map_iterate] at hq
  exact hq

private theorem relevant (target : ParticularTargetStatement) (roots : MatrixRootsStatement)
    (gal : NormGaloisStatement.{0}) (approx : DiagramApproximationStatement.{0})
    (hc : Charts X D) (hf : FixedExtension X D) : geometric X D := by
  constructor
  · obtain ⟨B, hb⟩ := hc.1
    obtain ⟨T, ht⟩ := target B hb X.base.dense hf.1 hf.2
    obtain ⟨ξ, U, hξ, hi, ⟨δ, _, _⟩, _⟩ := realize roots gal hb.1 ht
    exact ⟨B, T, ξ, U, hξ, hi, ⟨δ⟩⟩
  · intro v
    obtain ⟨B, hb⟩ := hc.2 v
    obtain ⟨T, ht⟩ := target B hb (X.base.localDense v) hf.1
      (fun g w => hf.2 g (X.base.localization v w))
    refine ⟨B, T, ?_⟩
    exact regular approx (completion_norm F v) (T := T) (local_order X v)
      (realize roots gal hb.1 ht)

private theorem elliptic (hr : Rigid X D) : D.datum.IsElliptic := by
  intro g hg
  obtain ⟨hd, hcomm⟩ := connectedComponentIn_subset _ _ hg
  have h : g = 1 := hr g (D.datum.le hd) fun x hx =>
    congrArg Prod.fst (hcomm (x, 1) hx)
  rw [h]
  exact (Endoscopy.Data.center X.L.toMatrixLGroup).one_mem

private theorem unramified (hn : Normalized X V) (hf : FixedExtension X D) :
    X.UnramifiedOutside D V := by
  intro v hv w hw
  exact (hf.2 1 (X.base.localization (.inr v) w)).mpr
    ⟨hn v hv w hw, (mul_one _).trans (one_mul _).symm⟩

end ParticularInclusion
open ParticularInclusion

/-- The prescribed datum is included, with one index in the given family. -/
theorem particularInclusion : ParticularInclusionStatement.{u} := by
  intro target roots gal approx F _ _ V S i D X hp he hn hc hf hr
  have hinc : (S.input i).Included D := by
    refine ⟨?_, elliptic hr, unramified hn hf, fun h => ?_⟩
    · rw [he]
      exact relevant target roots gal approx hc hf
    · exact (descentOuter.{u}.2.1 X h.2.1 hp).elim
  obtain ⟨j, x, hx⟩ := (S.family i).exhaustive D hinc
  refine ⟨hinc, j, ⟨x, hx⟩, ?_⟩
  rintro k ⟨y, hy⟩
  exact (S.family i).distinct k j ⟨_, hy.trans hx.symm⟩

end Langlands.Stabilization.Descent
