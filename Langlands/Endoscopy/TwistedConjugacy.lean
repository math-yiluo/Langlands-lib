import Langlands.Endoscopy.TwistedSpaceExamples
import Langlands.GroupScheme.CocycleCohomology
import Langlands.GroupScheme.GaloisCocycle

/-! # Rational classes inside a geometric twisted orbit

The boundary for `x⁻¹ δ x` is `x σ(x)⁻¹`, as in Mœglin–Waldspurger I.4.4.
The geometric orbit gives the stable class in the strongly regular application
with connected centralizer. The pointwise definitions do not impose regularity.
-/

noncomputable section

namespace Langlands.Endoscopy.TwistedConjugacy

universe u v w

section Cohomology

variable (Γ : Type u) (G : Type v) [Group Γ] [Group G] [MulDistribMulAction Γ G]

/-- Nonabelian left cocycles on points. -/
abbrev Cocycle := {z : Γ → G // ∀ σ τ, z (σ * τ) = z σ * σ • z τ}

/-- The change of cochain convention of `GroupScheme.GaloisCocycle.value_twist`. -/
def cohomologySetoid : Setoid (Cocycle Γ G) where
  r z t := ∃ a : G, ∀ σ : Γ, t.val σ = a⁻¹ * z.val σ * σ • a
  iseqv := by
    constructor
    · exact fun z => ⟨1, fun σ => by simp⟩
    · rintro z t ⟨a, ha⟩
      exact ⟨a⁻¹, fun σ => by rw [ha, inv_inv, smul_inv']; group⟩
    · rintro z t r ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a * b, fun σ => by rw [hb, ha, smul_mul']; group⟩

/-- Algebraic first cohomology as a pointed set. -/
abbrev H1 := Quotient (cohomologySetoid Γ G)

/-- The distinguished class of the unit cocycle. -/
def neutral : H1 Γ G := Quotient.mk _ ⟨fun _ => 1, fun σ τ => by simp⟩

/-- Rational group elements. -/
def fixedGroup : Subgroup G where
  carrier := MulAction.fixedPoints Γ G
  one_mem' σ := smul_one σ
  mul_mem' {x y} hx hy σ := by rw [smul_mul', hx σ, hy σ]
  inv_mem' {x} hx σ := by rw [smul_inv', hx σ]

variable {G}

/-- Boundary in the ambient group. -/
def boundary (x : G) (σ : Γ) : G := x * (σ • x)⁻¹

end Cohomology

section Scheme

open _root_.AlgebraicGeometry Langlands.GroupScheme CategoryTheory
open scoped CategoryTheory.MonObj

variable {F L : Type u} [Field F] [Field L] [Algebra F L]
  {A : GroupScheme (Spec (CommRingCat.of F))}

/-- Evaluate an all-test-schemes cocycle at coefficient automorphisms. -/
def schemeValues (ξ : GroupScheme.Cocycle A (GaloisCocycle.cover F L)) :
    Cocycle (L ≃ₐ[F] L) (A.affinePoints (CommAlgCat.of F L)) :=
  ⟨GaloisCocycle.value ξ, GaloisCocycle.value_mul ξ⟩

/-- Evaluation descends through the fixed-cover nonabelian cohomology setoid. -/
def schemeClasses :
    Quotient (GroupScheme.Cocycle.cohomologySetoid A (GaloisCocycle.cover F L)) →
      H1 (L ≃ₐ[F] L) (A.affinePoints (CommAlgCat.of F L)) :=
  Quotient.lift (fun ξ => Quotient.mk _ (schemeValues ξ)) (by
    rintro ξ ζ ⟨a, ha⟩
    apply Quotient.sound
    refine ⟨a, fun σ => ?_⟩
    exact (ha (𝟙 _) (GaloisCocycle.arrow F L σ)).trans (GaloisCocycle.value_twist ξ a σ))

/-- The scheme coboundary is exactly the ambient transporter formula. -/
theorem schemeValues_coboundary (x : A.affinePoints (CommAlgCat.of F L)) (σ : L ≃ₐ[F] L) :
    (schemeValues (GroupScheme.Cocycle.coboundary (G := A)
      (U := GaloisCocycle.cover F L) x)).val σ = x * (σ • x)⁻¹ :=
  GaloisCocycle.value_coboundary x σ

end Scheme

/-- A Galois-equivariant bitorsor of geometric points with rational origin. -/
structure Datum (Γ : Type u) (G : Type v) (X : Type w) [Group Γ] [Group G]
    [MulDistribMulAction Γ G] [MulAction Γ X] where
  space : TwistedSpace G X
  left : ∀ (σ : Γ) g p, σ • space.left g p = space.left (σ • g) (σ • p)
  right : ∀ (σ : Γ) p g, σ • space.right p g = space.right (σ • p) (σ • g)
  base : X
  fixed : ∀ σ : Γ, σ • base = base

namespace Datum

variable {Γ : Type u} {G : Type v} {X : Type w} [Group Γ] [Group G]
  [MulDistribMulAction Γ G] [MulAction Γ X] (D : Datum Γ G X)

/-- The orbit under the full geometric group. -/
def orbit : Set X := Set.range (fun x => D.space.conj x D.base)

/-- Rational points in this orbit. -/
abbrev RationalPoint := ↥(D.orbit ∩ MulAction.fixedPoints Γ X)

/-- Rational conjugacy restricted to these points. -/
def rationalSetoid : Setoid D.RationalPoint where
  r p q := D.space.IsConjugate (fixedGroup Γ G) p.val q.val
  iseqv := by
    have h (p : X) : D.space.conj 1 p = p := (D.space.centralizer p).one_mem
    constructor
    · exact fun p => ⟨1, (fixedGroup Γ G).one_mem, h p.val⟩
    · rintro p q ⟨x, hx, he⟩
      exact ⟨x⁻¹, (fixedGroup Γ G).inv_mem hx, by
        rw [← he, ← D.space.conj_mul, mul_inv_cancel, h]⟩
    · rintro p q r ⟨x, hx, he⟩ ⟨y, hy, hf⟩
      exact ⟨x * y, (fixedGroup Γ G).mul_mem hx hy, by rw [D.space.conj_mul, he, hf]⟩

abbrev RationalClasses := Quotient D.rationalSetoid

/-- The full geometric stabilizer, equipped below with the restricted action. -/
def centralizer : Subgroup G := D.space.centralizer D.base

theorem smul_conj (σ : Γ) (x : G) :
    σ • D.space.conj x D.base = D.space.conj (σ • x) D.base := by
  rw [TwistedSpace.conj, D.right, D.left, D.fixed, smul_inv']; rfl

instance centralizerAction : MulDistribMulAction Γ D.centralizer where
  smul σ c := ⟨σ • c.val, by
    change D.space.conj (σ • c.val) D.base = D.base
    rw [← D.smul_conj, show D.space.conj c.val D.base = D.base from c.property, D.fixed]⟩
  one_smul c := Subtype.ext (one_smul Γ c.val)
  mul_smul σ τ c := Subtype.ext (mul_smul σ τ c.val)
  smul_one σ := Subtype.ext (show σ • (1 : G) = 1 from smul_one σ)
  smul_mul σ c d := Subtype.ext (smul_mul' σ c.val d.val)

/-- Inclusion of the centralizer on cocycles. -/
def includeCocycle (z : Cocycle Γ D.centralizer) : Cocycle Γ G :=
  ⟨fun σ => (z.val σ).val, fun σ τ => congrArg Subtype.val (z.property σ τ)⟩

/-- The map on pointed sets induced by inclusion. -/
def includeH1 : H1 Γ D.centralizer → H1 Γ G :=
  Quotient.lift (fun z => Quotient.mk _ (D.includeCocycle z)) (by
    rintro z t ⟨a, ha⟩
    exact Quotient.sound ⟨a.val, fun σ => congrArg Subtype.val (ha σ)⟩)

/-- Fibre over the neutral class. -/
abbrev Kernel := {k : H1 Γ D.centralizer // D.includeH1 k = neutral Γ G}

def neutralKernel : D.Kernel := ⟨neutral Γ D.centralizer, rfl⟩

/-- Geometric transporters with rational endpoint. -/
abbrev Transporter := {x : G // D.space.conj x D.base ∈ MulAction.fixedPoints Γ X}

def endpoint (x : D.Transporter) : D.RationalPoint :=
  ⟨D.space.conj x.val D.base, ⟨x.val, rfl⟩, x.property⟩

def rationalClass (x : D.Transporter) : D.RationalClasses := Quotient.mk _ (D.endpoint x)

/-- The centralizer-valued cocycle for the right conjugation convention. -/
def transporterCocycle (x : D.Transporter) : Cocycle Γ D.centralizer := by
  refine ⟨fun σ => ⟨boundary Γ x.val σ, ?_⟩, ?_⟩
  · change D.space.conj (x.val * (σ • x.val)⁻¹) D.base = D.base
    have he : D.space.conj (σ • x.val) D.base = D.space.conj x.val D.base :=
      (D.smul_conj σ x.val).symm.trans (x.property σ)
    rw [D.space.conj_mul, ← he, ← D.space.conj_mul, mul_inv_cancel]
    exact D.centralizer.one_mem
  · intro σ τ
    apply Subtype.ext
    change boundary Γ x.val (σ * τ) = boundary Γ x.val σ * σ • boundary Γ x.val τ
    simp only [boundary, smul_mul', smul_inv', mul_smul]
    group

def invariant (x : D.Transporter) : D.Kernel := by
  refine ⟨Quotient.mk _ (D.transporterCocycle x), ?_⟩
  change Quotient.mk (cohomologySetoid Γ G) (D.includeCocycle (D.transporterCocycle x)) = _
  apply Quotient.sound
  refine ⟨x.val, fun σ => ?_⟩
  change 1 = x.val⁻¹ * (x.val * (σ • x.val)⁻¹) * σ • x.val
  group

/-- Continuity into discrete ambient points requires only locally constant orbit maps. -/
theorem locallyConstant [TopologicalSpace Γ] (h : ∀ g : G, IsLocallyConstant (fun σ : Γ => σ • g))
    (x : D.Transporter) : IsLocallyConstant (fun σ => ((D.transporterCocycle x).val σ).val) :=
  (h x.val).comp (fun g => x.val * g⁻¹)

/-- The identity transporter represents the original point. -/
def identity : D.Transporter := ⟨1, by
  rw [show D.space.conj 1 D.base = D.base from D.centralizer.one_mem]
  exact D.fixed⟩

end Datum

/-- Changing the endpoint by a fixed element `r` changes the transporter by
left multiplication by a centralizer element and right multiplication by `r`.
The case `r = 1` is independence of the transporter for a single point. -/
def TransporterChangeStatement : Prop :=
  ∀ {Γ : Type u} {G : Type v} {X : Type w} [Group Γ] [Group G]
    [MulDistribMulAction Γ G] [MulAction Γ X] (D : Datum Γ G X)
    (x y : D.Transporter) (r : fixedGroup Γ G),
    D.space.conj r.val (D.endpoint x).val = (D.endpoint y).val →
    (∃ c : D.centralizer, y.val = c.val * x.val * r.val ∧
      ∀ σ : Γ, (D.transporterCocycle y).val σ =
        c * (D.transporterCocycle x).val σ * (σ • c)⁻¹) ∧
    D.invariant x = D.invariant y

/-- An ambient trivialization exists for every kernel representative.
Each such trivialization recovers a rational endpoint and the original cocycle. -/
def ReconstructionStatement : Prop :=
  ∀ {Γ : Type u} {G : Type v} {X : Type w} [Group Γ] [Group G]
    [MulDistribMulAction Γ G] [MulAction Γ X] (D : Datum Γ G X)
    (z : Cocycle Γ D.centralizer),
    (D.includeH1 (Quotient.mk _ z) = neutral Γ G ↔
      ∃ x : G, ∀ σ : Γ, (z.val σ).val = x * (σ • x)⁻¹) ∧
    ∀ x : G, (∀ σ : Γ, (z.val σ).val = x * (σ • x)⁻¹) →
      ∃ hx : D.space.conj x D.base ∈ MulAction.fixedPoints Γ X,
        D.transporterCocycle ⟨x, hx⟩ = z

/-- Pointed classification, with the equivalence fixed on every transporter. -/
def ParametrizationStatement : Prop :=
  ∀ {Γ : Type u} {G : Type v} {X : Type w} [Group Γ] [Group G]
    [MulDistribMulAction Γ G] [MulAction Γ X] (D : Datum Γ G X),
    ∃ e : D.RationalClasses ≃ D.Kernel,
      (∀ x : D.Transporter, e (D.rationalClass x) = D.invariant x) ∧
      e (D.rationalClass D.identity) = D.neutralKernel

section Examples

variable (Γ : Type u) {G : Type v} [Group Γ] [Group G] [MulDistribMulAction Γ G]

/-- The chart with a Galois-equivariant twisting automorphism. -/
def ofAut (θ : G ≃* G) (comm : ∀ (σ : Γ) g, σ • θ g = θ (σ • g)) (δ : G)
    (hδ : ∀ σ : Γ, σ • δ = δ) : Datum Γ G G where
  space := TwistedSpace.ofAut θ
  left := smul_mul'
  right σ p g := (smul_mul' σ p (θ g)).trans (congrArg (σ • p * ·) (comm σ g))
  base := δ
  fixed := hδ

/-- Untwisted specialization to the ordinary bitorsor. -/
def ordinary (δ : G) (hδ : ∀ σ : Γ, σ • δ = δ) : Datum Γ G G :=
  ofAut Γ (MulEquiv.refl G) (fun _ _ => rfl) δ hδ

theorem ordinary_space (δ : G) (hδ : ∀ σ : Γ, σ • δ = δ) :
    (ordinary Γ δ hδ).space = TwistedSpace.ordinary G := rfl

open BaseChange

/-- The coefficient action on matrices, kept local to the specialization. -/
@[instance_reducible] def matrixAction (F : Type u) (L : Type v) [Field F] [Field L] [Algebra F L] (n : ℕ) :
    MulDistribMulAction (L ≃ₐ[F] L) (GeneralLinear n L) where
  smul σ := entrywiseAut σ n
  one_smul := entrywiseAut_one_apply
  mul_smul σ τ x := entrywiseAut_mul_apply σ τ x
  smul_one σ := map_one (entrywiseAut σ n)
  smul_mul σ := map_mul (entrywiseAut σ n)

/-- `GLₙ(L)θ` for any twist commuting with the entrywise action over `F`. -/
def glDatum {F : Type u} {L : Type v} [Field F] [Field L] [Algebra F L] {n : ℕ}
    (θ : GeneralLinear n L ≃* GeneralLinear n L)
    (comm : ∀ (σ : L ≃ₐ[F] L) g, entrywiseAut σ n (θ g) = θ (entrywiseAut σ n g))
    (δ : GeneralLinear n L) (hδ : ∀ σ : L ≃ₐ[F] L, entrywiseAut σ n δ = δ) :
    letI := matrixAction F L n
    Datum (L ≃ₐ[F] L) (GeneralLinear n L) (GeneralLinear n L) :=
  letI := matrixAction F L n
  ofAut (L ≃ₐ[F] L) θ comm δ hδ

/-- Trivial coefficient action, including for noncommutative `G`. -/
@[instance_reducible] def trivialAction (Γ : Type u) (G : Type v) [Group Γ] [Group G] : MulDistribMulAction Γ G where
  smul _ g := g
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

section Trivial

variable {Δ : Type u} {A : Type v} [Group Δ] [Group A]

attribute [local instance] trivialAction

/-- Every transporter for ordinary conjugacy with trivial action has the unit invariant. -/
theorem trivial_invariant (δ x : A) :
    let D := ordinary Δ δ (fun _ => rfl)
    D.invariant ⟨x, fun _ => rfl⟩ = D.neutralKernel := by
  intro D
  apply Subtype.ext
  apply congrArg (Quotient.mk (cohomologySetoid Δ D.centralizer))
  apply Subtype.ext
  funext σ
  apply Subtype.ext
  exact mul_inv_cancel x

end Trivial
end Examples
end Langlands.Endoscopy.TwistedConjugacy
