import Langlands.Endoscopy.Classification.LateSplitSign
import Langlands.Endoscopy.Classification.LateHeckeFibre
import Langlands.Endoscopy.GlobalPacket.Exhaustion.EllipticOrbits

/-! # Evaluation of the ordinary comparison from individual stable terms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.Classification
open GlobalPacket GlobalPacket.Exhaustion Packet

universe u v w i g r o a b m n

namespace Late
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [CompactSpace (AdeleQuotient E)] {c : E ≃+* E} (s : Blocks c) (k : ECR.Kind)
    {X : HeckeStage F} {J : Type b} (B : HeckeSystem X J) (S : Finset (FinitePlace F))

/-- Endoscopic incidence at one level. Only the original datum lies over
zero. The lift sets also account for any outer multiplicity. -/
structure StableLifts where
  data : Finset J
  covers : B.active S ⊆ data
  orbits : EllipticOrbits.{m,n} (↥data) (Fin (orbitCount s k)) (components s k)
  iota : ∀ j : data, B.iota j.val = orbits.weight j
  original : ↥data
  unit : B.iota original.val = 1
  zero : ∀ j p, orbits.element j p = 0 ↔ j = original
  vector : ∀ j, orbits.Lift j → Packet.A s.Index
  represents : ∀ j p, s.family.centralRelations.mkQ (vector j p) = (orbits.element j p).val

variable {s k B S}

/-- The principal stable multiplicity formula and the expansion for each
proper product. The terms are indexed before the change of variables. -/
structure StableLifts.Values (L : StableLifts.{b,m,n} s k B S) (R : PairFactors s)
    (h : R.Signs) (y : B.Tests) (value : J → ℂ) (T : components s k → ℂ) : Prop where
  outside : ∀ j ∈ L.data, j ∉ B.active S → y j = 0
  principal : value L.original.val = Slice.scalar (s := s) (k := k) *
    (h.epsilon (arthur s k).val * T 0)
  smaller : ∀ j : L.data, j ≠ L.original → value j.val =
    ∑ p : L.orbits.Lift j, (L.orbits.parts j p : ℂ)⁻¹ *
      (parityCharacter (splitParity R (L.vector j p)) * T (L.orbits.element j p))

end Late

/-- For the actual globalized parameter the matching form and the series of
discrete copies have the same shifted value, with the global orbit factor. -/
def LateStableEvaluationStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)
    (R : PairFactors Γ.blocks) (h : R.Signs), Late.OddPairs R →
  ∀ {F : Type} [Field F] [NumberField F] [Algebra F Γ.E] {A : CuspidalData.{a}}
    {Z X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (P : HeckeParameter Z Γ.E A x.G.degree) (j : Late.CuspidalEmbedding Γ.c A)
    (D : HeckeDiscrete X) {J : Type b} (H : HeckeSystem X J)
    (q : ↥(X.U.CA X.D) → Z.U.CA Z.D) (C : ℝ → X.U.ClassParts X.D) (C' : ℝ → H.Classes),
    let ψ := j.parameter Γ.blocks Γ.degree
    H.Specializes P q C C' → Late.Evaluation P D H q C C' ψ →
    ∀ S, X.V ⊆ S → ∀ (f : X.Level S) (y : H.Tests), H.Matching S f y →
    ∀ (L : Late.StableLifts.{b,m,n} Γ.blocks x.G.kind H S)
      (T : Late.components Γ.blocks x.G.kind → ℂ),
      L.Values R h y (fun d => H.contribution P q C' ψ d (y d)) T →
      letI := Fintype.ofFinite (Late.components Γ.blocks x.G.kind)
      let v := Late.Slice.scalar (s := Γ.blocks) (k := x.G.kind) *
        ∑ z : Late.components Γ.blocks x.G.kind,
          h.epsilon z.val * T (Late.arthur Γ.blocks x.G.kind + z)
      P.form q C ψ (includeLevel f) = v ∧
      HasSum (fun a : D.parts q (P.t ψ) (P.c ψ) =>
        (D.mult a.val : ℂ) * D.character a.val (includeLevel f)) v

end Langlands.Endoscopy.Classification
