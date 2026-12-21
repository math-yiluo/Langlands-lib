import Langlands.Stabilization.Ordinary.EllipticComparison

/-! # Kottwitz representatives of the Galois elliptic index set -/

noncomputable section
open Langlands.Global Langlands.Galois
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic

theorem IsLocallyTrivialAt.of_cohomologous {W U : Type} [Group W] [Group U]
    {M : MatrixLGroup W} {c : W → ComplexGL M.n} {d : U →* W}
    (h : Cohomologous (M.weilPullback d) 1 (c ∘ d)) :
    IsLocallyTrivialAt M c d := by
  obtain ⟨z, hz, ht⟩ := h
  rw [center_weilPullback] at hz
  refine ⟨z⁻¹, (center M).inv_mem hz, fun σ x hx => ?_⟩
  have he : c (d σ) = 1 * (z * (x * z⁻¹ * x⁻¹)) := ht (x, σ) hx
  rw [he]
  group

/-- Read the local coboundary on a geometric closure map as a correction
for another embedding, for instance the standard one at a finite place. -/
theorem isLocallyTrivialAt_of_closureMap {F K : Type} [Field F] [Field K]
    [CharZero F] [Algebra F K] {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
    {a : Gal(AlgebraicClosure F/F) → ComplexGL L.n} (D : EndoscopicDatum L.untwisted a)
    (b : ClosureMap F K) (ι : AlgebraicClosure F →ₐ[F] AlgebraicClosure K)
    (h : Cohomologous (L.weilPullback b.res.toMonoidHom) 1 (D.cocycle ∘ b.res)) :
    IsLocallyTrivialAt L D.cocycle (decompositionMonoidHom K ι) := by
  obtain ⟨g, hg⟩ := b.res_conjugate ι
  obtain ⟨s, _, hs⟩ := D.split
  have hu : ((s g⁻¹).1, g⁻¹) ∈ L.group := by
    rw [show ((s g⁻¹).1, g⁻¹) = s g⁻¹ from Prod.ext rfl (hs g⁻¹).2.symm]
    exact D.le (hs g⁻¹).1
  apply IsLocallyTrivialAt.conjugate D.isCocycle
    (IsLocallyTrivialAt.of_cohomologous (M := L) (c := D.cocycle)
      (d := b.res.toMonoidHom) h) hu
  intro σ
  exact (show decompositionMonoidHom K ι σ =
      g⁻¹⁻¹ * (g⁻¹ * decompositionMonoidHom K ι σ * g) * g⁻¹ by group).trans
    (congrArg (fun y : Gal(AlgebraicClosure F/F) => g⁻¹⁻¹ * y * g⁻¹) (hg σ).symm)

end Langlands.Stabilization.Elliptic

namespace Langlands.Endoscopy.Global.Setting

variable {F : Type} [Field F] [NumberField F] (S : Setting F) (D : S.galoisForm.Datum)

private theorem galois_local_coboundary (v : Place F) :
    Cohomologous (S.galoisL.weilPullback (S.G.localization v).closure.res.toMonoidHom)
      1 (D.datum.cocycle ∘ (S.G.localization v).closure.res) := by
  rw [D.cocycle_eq]
  exact D.locallyCohomologous v

/-- Choose the actual conjugation cocycle as the representative of the
twisting class in the elliptic datum. -/
def toElliptic (hD : D.datum.IsElliptic) : EllipticDatum F S.galoisL where
  a := D.cocycle
  D := D.datum
  elliptic := hD
  finite_lift v := isLocallyTrivialAt_of_closureMap (L := S.galoisL) D.datum
    (S.G.localization (.inr v)).closure _ (S.galois_local_coboundary D (.inr v))
  real_lift w := isLocallyTrivialAt_of_closureMap (L := S.galoisL) D.datum
    (S.G.localization (.inl w.1)).closure _ (S.galois_local_coboundary D (.inl w.1))

theorem fromEllipticGalois_toElliptic (hD : D.datum.IsElliptic) :
    S.fromEllipticGalois (S.toElliptic D hD) = D := by
  obtain ⟨ha, c, d, he, hl⟩ := D
  cases d
  dsimp only at he
  subst c
  rfl

theorem fromElliptic_toElliptic (hD : D.datum.IsElliptic) :
    S.fromElliptic (S.toElliptic D hD) = S.ofGalois D :=
  congrArg S.ofGalois (S.fromEllipticGalois_toElliptic D hD)

variable (A B : EllipticDatum F S.galoisL)

theorem fromEllipticGalois_equivalent_iff :
    (S.fromEllipticGalois A).Equivalent (S.fromEllipticGalois B) ↔ ∃ x, A.IsIso B x :=
  Iff.rfl

theorem toElliptic_fromEllipticGalois :
    ∃ x, (S.toElliptic (S.fromEllipticGalois A) A.elliptic).IsIso A x := by
  rw [← S.fromEllipticGalois_equivalent_iff, S.fromEllipticGalois_toElliptic]
  exact S.galoisForm.setoid.refl _

/-- Isomorphism of elliptic data, ignoring the choice of a cohomologous
representative of the central cocycle. -/
def ellipticSetoid : Setoid (EllipticDatum F S.galoisL) :=
  S.galoisForm.setoid.comap S.fromEllipticGalois

theorem ellipticSetoid_iff : S.ellipticSetoid.r A B ↔ ∃ x, A.IsIso B x := Iff.rfl

/-- Isomorphism classes of Kottwitz data selected by `P` on the Galois form. -/
def EllipticClassesWith (P : S.galoisForm.Datum → Prop) :=
  Quotient (S.ellipticSetoid.comap
    (Subtype.val : {A : EllipticDatum F S.galoisL // P (S.fromEllipticGalois A)} → _))

variable (P : S.galoisForm.Datum → Prop)

def ellipticClass (h : P (S.fromEllipticGalois A)) : S.EllipticClassesWith P :=
  Quotient.mk _ ⟨A, h⟩

theorem ellipticClass_eq_iff (ha : P (S.fromEllipticGalois A))
    (hb : P (S.fromEllipticGalois B)) :
    S.ellipticClass A P ha = S.ellipticClass B P hb ↔ ∃ x, A.IsIso B x :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- The choice of central cocycle disappears on passage to isomorphism classes. -/
def ellipticClassesEquiv (hP : ∀ D, P D → D.datum.IsElliptic) :
    S.EllipticClassesWith P ≃ S.galoisForm.ClassesWith P where
  toFun := Quotient.map' (Subtype.map S.fromEllipticGalois (fun _ h => h)) (fun _ _ h => h)
  invFun := Quotient.map'
    (fun a : {D : S.galoisForm.Datum // P D} =>
      ⟨S.toElliptic a.val (hP _ a.property), by
        rw [S.fromEllipticGalois_toElliptic]
        exact a.property⟩) (by
          intro a b h
          change (S.fromEllipticGalois (S.toElliptic a.val (hP _ a.property))).Equivalent
            (S.fromEllipticGalois (S.toElliptic b.val (hP _ b.property)))
          rw [S.fromEllipticGalois_toElliptic, S.fromEllipticGalois_toElliptic]
          exact h)
  left_inv := by
    intro a
    induction a using Quotient.inductionOn with | h a =>
      exact Quotient.sound (S.toElliptic_fromEllipticGalois a.val)
  right_inv := by
    intro d
    induction d using Quotient.inductionOn with | h d =>
      apply Quotient.sound
      change (S.fromEllipticGalois (S.toElliptic d.val (hP _ d.property))).Equivalent d.val
      rw [S.fromEllipticGalois_toElliptic]
      exact S.galoisForm.setoid.refl _

theorem ellipticClassesEquiv_mk (hP : ∀ D, P D → D.datum.IsElliptic)
    (h : P (S.fromEllipticGalois A)) :
    S.ellipticClassesEquiv P hP (S.ellipticClass A P h) =
      ClassesWith.mk (S.fromEllipticGalois A) h := rfl

theorem ellipticClassesEquiv_symm_mk (hP : ∀ D, P D → D.datum.IsElliptic) (h : P D) :
    (S.ellipticClassesEquiv P hP).symm (ClassesWith.mk D h) =
      S.ellipticClass (S.toElliptic D (hP D h)) P
        (by rw [S.fromEllipticGalois_toElliptic]; exact h) := rfl

/-- The indexing equivalence for the elliptic classes unramified outside `V`. -/
def ellipticOutsideEquiv (V : Finset (Place F)) :
    S.EllipticClassesWith (S.galoisForm.IsEllipticOutside V) ≃ S.galoisForm.EellOutside V :=
  S.ellipticClassesEquiv _ (fun _ h => h.2.1)

/-- The corresponding inclusion into the classes for the given Weil groups. -/
def ellipticOutsideEmbedding (V : Finset (Place F)) :
    S.EllipticClassesWith (S.galoisForm.IsEllipticOutside V) ↪ S.EellOutside V :=
  (S.ellipticOutsideEquiv V).toEmbedding.trans (S.ofGaloisEellOutside V)

theorem ellipticOutsideEmbedding_mk {V : Finset (Place F)}
    (h : S.galoisForm.IsEllipticOutside V (S.fromEllipticGalois A)) :
    S.ellipticOutsideEmbedding V (S.ellipticClass A _ h) =
      ClassesWith.mk (S.fromElliptic A) (S.ofGalois_isEllipticOutside _ h) := rfl

theorem range_ellipticOutsideEmbedding (V : Finset (Place F)) :
    Set.range (S.ellipticOutsideEmbedding V) = Set.range (S.ofGaloisEellOutside V) := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨S.ellipticOutsideEquiv V a, rfl⟩
  · rintro ⟨d, rfl⟩
    obtain ⟨a, rfl⟩ := (S.ellipticOutsideEquiv V).surjective d
    exact ⟨a, rfl⟩

end Langlands.Endoscopy.Global.Setting
