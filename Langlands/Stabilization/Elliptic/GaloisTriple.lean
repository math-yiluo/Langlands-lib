import Langlands.Stabilization.Elliptic.EllipticTriple
import Langlands.Stabilization.Elliptic.GaloisDatum

/-! # Elliptic endoscopic data and triples over a number field, without sections

Kottwitz, *Stable trace formula: cuspidal tempered terms* (1984), §§7.1–7.6, in the
matrix model: the datum is an extension of the Galois group inside `ᴸG`, and the triple
carries the L-group of its quasi-split group as a separate subgroup with its own dual model,
inducing the same outer action on the endoscopic dual group.
-/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data
open Galois NumberField IsDedekindDomain
open scoped Pointwise

set_option maxHeartbeats 800000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F]
local notation "K" => AlgebraicClosure F
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- An elliptic endoscopic datum (Kottwitz (1984), §§7.1, 7.3) whose central cocycle is
locally trivial at the finite and real places. -/
structure GaloisEllipticDatum (F : Type) [Field F] [NumberField F]
    (L : MatrixLGroup Gal(AlgebraicClosure F/F)) where
  D : ExtensionDatum L
  elliptic : D.IsElliptic
  finite_lift : ∀ v : HeightOneSpectrum (𝓞 F), IsLocallyTrivialAt L D.cocycle
    (decompositionMonoidHom (v.adicCompletion F) ((PlaceEmbeddings.standard F).finite v))
  real_lift : ∀ w : {w : InfinitePlace F // w.IsReal}, IsLocallyTrivialAt L D.cocycle
    (decompositionMonoidHom w.1.Completion ((PlaceEmbeddings.standard F).infinite w.1))

variable [NumberField F]

/-- Kottwitz's isomorphism of data on the dual side, (7.2.1), (7.2.2) and (7.3.1). -/
def GaloisEllipticDatum.IsIso (A B : GaloisEllipticDatum F L) (x : ComplexGL L.n) : Prop :=
  x ∈ L.dual ∧
  ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) x) • A.D.group =
    B.D.group ∧
  ∃ z : ComplexGL L.n, z ∈ Endoscopy.Data.center L ∧ x * A.D.s * x⁻¹ = z * B.D.s

theorem GaloisEllipticDatum.isIso_iff (A B : GaloisEllipticDatum F L) (x : ComplexGL L.n) :
    A.IsIso B x ↔ A.D.IsEquivalence B.D x :=
  Iff.rfl

/-- An elliptic datum together with a quasi-split group `H` and its L-group: a subgroup
`galoisGroup` of `GL_n(ℂ) × Γ` with dual group `Ĥ`, carrying the dual model of `H`. Conjugation
by each element of the datum's extension over `σ` agrees on `Ĥ`, up to an inner automorphism
of `Ĥ`, with conjugation by an element of `galoisGroup` over `σ`. -/
structure GaloisEllipticTriple (F : Type) [Field F] [NumberField F]
    (L : MatrixLGroup Gal(AlgebraicClosure F/F)) extends GaloisEllipticDatum F L where
  H : GroupScheme (Spec (CommRingCat.of F))
  quasiSplit : IsQuasiSplit H
  /-- The Galois form `ᴸH` of the L-group of `H`. -/
  galoisGroup : Subgroup (ComplexGL L.n × Gal(AlgebraicClosure F/F))
  connected : IsConnected ((fun g => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
    (galoisGroup : Set (ComplexGL L.n × Gal(AlgebraicClosure F/F))))
  dual_eq : (⟨L.n, galoisGroup, connected⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual =
    D.dual
  outer : ∀ x ∈ D.group, ∃ g : ComplexGL L.n, (g, x.2) ∈ galoisGroup ∧
    ∃ h ∈ D.dual, ∀ y ∈ D.dual, x.1 * y * x.1⁻¹ = (g * h) * y * (g * h)⁻¹
  model : DualModel F H ⟨L.n, galoisGroup, connected⟩

namespace GaloisEllipticTriple

variable (A B : GaloisEllipticTriple F L)

/-- The L-group `ᴸH` of the triple. -/
abbrev galoisL : MatrixLGroup Gal(AlgebraicClosure F/F) := ⟨L.n, A.galoisGroup, A.connected⟩

/-- The dual isomorphism `x` realizes the inverse of the pullback by `e` on
maximal tori, up to conjugacy in the target dual group. -/
def Realizes (e : A.H ≅ B.H) (x : ComplexGL L.n) : Prop :=
  A.toGaloisEllipticDatum.IsIso B.toGaloisEllipticDatum x ∧
  ∀ b : Choice F A.H, ∃ (c : Choice F B.H) (f : b.torus ≅ c.torus),
    b.inclusion ≫ e.hom = CommGroupScheme.groupHom f.hom ≫ c.inclusion ∧
    ∃ y : ComplexGL L.n, y ∈ B.D.dual ∧ ∀ z : TorusDualPoints c,
      let u : ComplexGL L.n := A.model.embed b (dualPullback b c
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f.hom) z)
      y * (x * u * x⁻¹) * y⁻¹ = B.model.embed c z

/-- An isomorphism of the two triples over `F`. -/
def IsIso (e : A.H ≅ B.H) : Prop := ∃ x, A.Realizes B e x

/-- Isomorphism of elliptic triples. -/
def Equivalent : Prop := ∃ e, A.IsIso B e

/-- The two rational isomorphisms differ by an inner automorphism over the
algebraic closure, hence by a rational adjoint point. -/
def InnerRelated (e e' : A.H ≅ B.H) : Prop :=
  let BC := GroupScheme.baseChange (algebraBaseMap F K)
  ∃ h : rationalPoints (BC.obj B.H), BC.map e'.hom = BC.map e.hom ≫ ((BC.obj B.H).innerIso h).hom

/-- The dual tori of `H` lie in `Ĥ`. -/
theorem embed_mem_dual (b : Choice F A.H) (z : TorusDualPoints b) :
    A.model.embed b z ∈ A.D.dual := by
  rw [← A.dual_eq]
  exact (A.model.isDual b).2.1 ⟨z, rfl⟩

/-- Each `σ` has a lift in the extension that acts on the dual torus of `b` exactly as
`σ` acts on its cocharacters. -/
theorem exists_lift_embed (b : Choice F A.H) (σ : Gal(AlgebraicClosure F/F)) :
    ∃ g : ComplexGL L.n, (g, σ) ∈ A.D.group ∧ ∀ z : TorusDualPoints b,
      g * A.model.embed b z * g⁻¹ =
        A.model.embed b (z.comp (torusAction b σ⁻¹).toAddMonoidHom.toMultiplicative) := by
  obtain ⟨x, hx⟩ := A.D.onto σ
  obtain ⟨y, hy, h, hh, hxy⟩ := A.outer (x, σ) hx
  obtain ⟨g, hg, hgj⟩ := (A.model.isDual b).2.2.2.2.2 σ
  have hk : y⁻¹ * g ∈ A.D.dual := by
    rw [← A.dual_eq]
    change (y⁻¹ * g, (1 : Gal(AlgebraicClosure F/F))) ∈ A.galoisGroup
    simpa using A.galoisGroup.mul_mem (A.galoisGroup.inv_mem hy) hg
  let k : ComplexGL L.n := h⁻¹ * (y⁻¹ * g)
  have hkd : k ∈ A.D.dual := A.D.dual.mul_mem (A.D.dual.inv_mem hh) hk
  refine ⟨x * k, ?_, fun z => ?_⟩
  · have hm := A.D.group.mul_mem hx (Subgroup.mem_comap.mp hkd)
    simpa using hm
  · have hz : k * A.model.embed b z * k⁻¹ ∈ A.D.dual :=
      A.D.dual.mul_mem (A.D.dual.mul_mem hkd (A.embed_mem_dual b z)) (A.D.dual.inv_mem hkd)
    have h1 := hxy _ hz
    calc x * k * A.model.embed b z * (x * k)⁻¹
        = x * (k * A.model.embed b z * k⁻¹) * x⁻¹ := by group
      _ = y * h * (k * A.model.embed b z * k⁻¹) * (y * h)⁻¹ := h1
      _ = g * A.model.embed b z * g⁻¹ := by simp only [k]; group
      _ = _ := hgj z

end GaloisEllipticTriple

/-- The elliptic case of the comparison of data and triples in Kottwitz (1984), §7.6: every
datum has finite `Out` and comes from a triple; every isomorphism of data is realized by an
isomorphism of triples; and two realizations differ by an inner automorphism exactly when
the dual elements differ by an element of `outKernel`. -/
def GaloisEllipticTripleStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)}, IsQuasiSplit G →
    Nonempty (DualModel F G L) →
    (∀ D : GaloisEllipticDatum F L, Finite D.D.Out ∧
      ∃ A : GaloisEllipticTriple F L, A.toGaloisEllipticDatum = D) ∧
    ∀ A B : GaloisEllipticTriple F L,
      (∀ x, A.toGaloisEllipticDatum.IsIso B.toGaloisEllipticDatum x → ∃ e, A.Realizes B e x) ∧
      ∀ e e' x x', A.Realizes B e x → A.Realizes B e' x' →
        (A.InnerRelated B e e' ↔ x' * x⁻¹ ∈ B.D.outKernel)

/-! ## Comparison with the split formulation -/

namespace EllipticDatum

/-- A split elliptic datum as an extension datum. -/
def toGalois (A : EllipticDatum F L) : GaloisEllipticDatum F L where
  D := ExtensionDatum.ofSplit (galois_hasSmallOpenSubgroups F) A.D
  elliptic := A.elliptic
  finite_lift := A.finite_lift
  real_lift := A.real_lift

theorem toGalois_D (A : EllipticDatum F L) :
    A.toGalois.D = ExtensionDatum.ofSplit (galois_hasSmallOpenSubgroups F) A.D := rfl

theorem toGalois_isIso_iff (A B : EllipticDatum F L) (x : ComplexGL L.n) :
    A.toGalois.IsIso B.toGalois x ↔ A.IsIso B x :=
  Iff.rfl

end EllipticDatum

namespace EllipticTriple

/-- A split elliptic triple as a triple whose L-group of `H` is the embedded extension. -/
def toGalois (A : EllipticTriple F L) : GaloisEllipticTriple F L where
  toGaloisEllipticDatum := A.toEllipticDatum.toGalois
  H := A.H
  quasiSplit := A.quasiSplit
  galoisGroup := A.D.group
  connected := A.connected
  dual_eq := rfl
  outer x hx := ⟨x.1, hx, 1, Subgroup.one_mem _, fun y _ => by group⟩
  model := A.model

variable (A B : EllipticTriple F L)

theorem toGalois_H : A.toGalois.H = A.H := rfl

theorem toGalois_galoisGroup : A.toGalois.galoisGroup = A.D.group := rfl

theorem toGalois_realizes_iff (e : A.H ≅ B.H) (x : ComplexGL L.n) :
    A.toGalois.Realizes B.toGalois e x ↔ A.Realizes B e x :=
  Iff.rfl

theorem toGalois_isIso_iff (e : A.H ≅ B.H) : A.toGalois.IsIso B.toGalois e ↔ A.IsIso B e :=
  Iff.rfl

theorem toGalois_equivalent_iff : A.toGalois.Equivalent B.toGalois ↔ A.Equivalent B :=
  Iff.rfl

theorem toGalois_innerRelated_iff (e e' : A.H ≅ B.H) :
    A.toGalois.InnerRelated B.toGalois e e' ↔ A.InnerRelated B e e' :=
  Iff.rfl

theorem toGalois_outKernel : B.toGalois.D.outKernel = B.D.outKernel :=
  ExtensionDatum.ofSplit_outKernel (galois_hasSmallOpenSubgroups F) B.D

end EllipticTriple

end Langlands.Stabilization.Elliptic
