import Langlands.Stabilization.Descent.DescentFirst
import Langlands.Stabilization.Descent.DescentInfinity

/-! # The reverse inclusion for the image in the three-factor quotient -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic Endoscopy.LocalDuality Endoscopy.StableOrbit
  Endoscopy.TwistedConjugacy DescentDiagonal DescentInclusion DescentFirst

open scoped TwistedElliptic.Adelic

universe u v

namespace DescentReverse

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {I H S : Type u} [Group I] [Group H] [Group S]
  [MulDistribMulAction (Gal F) I] [MulDistribMulAction (Gal F) H]
  [MulDistribMulAction (Gal F) S] {E : CoeffComplex (Gal F)} [Subsingleton E.A]
  {P : DescentCover E S H} {V : Type u} {A : DescentAdelic P V}

/-- Lifts of the first two coordinates and the local factorizations with
compact factors `k` used to choose a representative in VII.7.7. -/
def Lifts (D : DescentInclusion (Gal F) I H) (π : Geom G →* I)
    (e : TorusPoints T →* Points G) (L : V → Place e)
    (k : ∀ v, (A.place v).H) (a : A.Choice) (u₁ q₁ : Adelic.First T) (q₂ : A.Q₂) : Prop :=
  ∃ (m : Points G) (α : LocallyConstant (Gal F) (Geom G))
    (β : LocallyConstant (Gal F) (TorusPoints T))
    (Y : H) (j : Geom G) (ζ : I) (g : fixedGroup (Gal F) H)
    (f : ∀ v, fixedGroup (A.place v).Λ (A.place v).H)
    (h : ∀ v, fixedGroup (A.place v).Λ (A.place v).T)
    (i : ∀ v, (A.place v).H),
    (∀ σ, Adelic.diagonal G (α σ) = m * (e (β σ))⁻¹ * (σ • m)⁻¹) ∧
    (∀ σ, ∃ z ∈ Subgroup.center I, boundary (Gal F) Y σ = D.j (π (α σ) * z)) ∧
    ζ ∈ Subgroup.center I ∧
    P.c a.z * P.π a.y = D.j (π j * ζ) * Y * g.val ∧
    (∀ σ, boundary (Gal F) (P.c a.z * P.π a.y) σ ∈ (Subgroup.center I).map D.j) ∧
    (∃ b : Cocycle (Gal F) (Adelic.Classes T), (∀ σ, b.val σ = Adelic.proj T (β σ)) ∧
      ∃ hb : IsLocallyConstant b.val, lcClass b hb = q₁) ∧
    (∃ t : LocallyConstantH1 (Gal F) (TorusPoints T), project T t = u₁ ∧
      ∀ v, (L v).Represents (Adelic.diagonal G j * m) t) ∧
    A.Represents f q₂ ∧
    ∀ v, let p := A.place v
      p.base Y = i v * k v * (f v).val * p.Q.π (h v).val ∧
      p.Q.c (a.w v) * p.Q.π (a.i v * a.k v) = p.base (D.j (π j * ζ)) * i v * k v

end DescentReverse

local instance {B₁ B₂ B₃ : Type u} [CommGroup B₁] [CommGroup B₂] [CommGroup B₃]
    (R : DescentDiagram B₁ B₂ B₃) : CommGroup R.Infinity := inferInstance

/-- The second coordinate comparison and the reverse inclusion of VII.7.7
given the lift data and a map on classes computed by the triples. -/
def DescentReverseStatement : Prop :=
  (∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ] (E : CoeffComplex Γ) [Subsingleton E.A]
    (S H : Type u) [Group S] [Group H] [MulDistribMulAction Γ S] [MulDistribMulAction Γ H]
    (P : DescentCover E S H) (V : Type u) (A : DescentAdelic P V)
    (a : A.Choice) (f : ∀ v, fixedGroup (A.place v).Λ (A.place v).H)
    (q : A.Q₂) (g : fixedGroup Γ H) (h : ∀ v, fixedGroup (A.place v).Λ (A.place v).T),
    A.Represents f q →
    (∀ v, (a.g v).val = (f v).val * (A.place v).Q.π (h v).val * (A.place v).base g.val) →
    a.second = q) ∧
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I H S : Type u) [Group I] [Group H]
    [Group S] [MulDistribMulAction (Gal F) I] [MulDistribMulAction (Gal F) H]
    [MulDistribMulAction (Gal F) S] (D : DescentInclusion (Gal F) I H)
    (π : Geom G →* I) (e : TorusPoints T →* Points G)
    (E : CoeffComplex (Gal F)) [Subsingleton E.A] (P : DescentCover E S H)
    (V : Type u) (A : DescentAdelic P V) (L : V → Place e)
    (K : ∀ v, Set (A.place v).H) (W : V → Type u) [∀ v, CommGroup (W v)]
    (κ : ∀ v, K v → W v) (U Q : Type u) [CommGroup U] [CommGroup Q]
    (C : A.Representatives.{u,v} U (Adelic.First T) (∀ v, W v))
    (compact : C.X → ∀ v, K v) (R : DescentDiagram (Adelic.First T) A.Q₂ (∀ v, W v))
    (qInf : U →* R.Infinity) (q₀ : R.Infinity →* Q),
    (∀ (σ : Gal F) a, π (σ • a) = σ • π a) → (Subgroup.center I).comap π ≤ Subgroup.center (Geom G) →
    Function.Injective e → (∀ (σ : Gal F) a, e (σ • a) = σ • e a) →
    DescentDiagonal.center G ≤ Subgroup.center (Points G) →
    DescentDiagonal.center G ≤ (Adelic.diagonal T.toGrp).range.map e →
    Function.Injective (fun t v => (L v).restrict t) →
    (∀ r, qInf (C.cls r) = R.project (C.triple r)) →
    (∀ r v, C.third r v = κ v (compact r v)) →
    (∀ q, R.project q ∈ q₀.ker →
      ∃ (k : ∀ v, K v) (r : C.X), (∀ v, κ v (k v) = q.2.2 v) ∧ compact r = k ∧
        DescentReverse.Lifts D π e L (fun v => (k v).val) (C.lifts r) (C.first r) q.1 q.2.1) →
    q₀.ker ≤ qInf.range

end Langlands.Stabilization.Descent
