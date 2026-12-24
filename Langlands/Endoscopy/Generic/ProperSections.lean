import Langlands.Endoscopy.Generic.ProperInduction
import Langlands.Endoscopy.Generic.CalibratedGerms
import Langlands.Endoscopy.Tempered.SectionSlicesStatement

/-! # Generic induction with masses on local sections of the adjoint quotient -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Tempered Parameter Filter

universe g i s v e h j t z d o p k l r b u

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] {w : WhittakerDatum F G}
    {P : FiniteParameter F} {S : Type s} [Group S] [Fintype S] {C : P.Components S}

/-- Local sections at the regular representatives, with stabilizer masses
for those representatives and the incident semisimple orbits. -/
def GermModel.SectionLaw [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] {ψ : UnitaryAdditiveCharacter F}
    {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) {m : ℕ} (f : A.Y → Fin m → F)
    (X : OrbitRow μ A.Y) (c : Fˣ) (Δ : O → ℂ) : Prop :=
  (∀ i j, ∀ g : G, g • (X.term i).x = (X.term j).x → i = j) ∧
  (∀ i j, f (X.term i).x = f (X.term j).x) ∧
  (∀ y z, f y = f z → f (c ^ 2 • y) = f (c ^ 2 • z)) ∧
  ∀ r (N : OrbitTerm μ A.Y), N.x = A.x r → A.D.regular r = N.integral →
    ∃ (K : Subgroup G) (η : (Fin m → F) → A.Y) (j : Fin X.count) (a b : ℂ),
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ η (f 0) = N.x ∧ ContinuousAt η (f 0) ∧
      (∀ᶠ y in 𝓝 N.x, ∃ g ∈ K, g • η (f y) = y) ∧
      (X.term j).weight = Δ r * a ∧ b ≠ 0 ∧ N.IntersectionMass K 1 b ∧
      ∀ᶠ n : ℕ in atTop, ∃ g : G,
        (c ^ 2) ^ n • (g⁻¹ • (X.term j).x) = η (f ((c ^ 2) ^ n • (X.term j).x)) ∧
        (X.term j).IntersectionMass K g (a * (dilationRadius c ^ A.D.dim) ^ n * b)

/-- Local data at one proper realization. The ratio of the Whittaker
and opposite factors enters inversely on the Fourier side. -/
inductive EndoscopicPacket.Sections [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (Q : SmoothPacket.{0,g,i,s,v,e} w C) {x : P.centralizer}
    (D : EndoscopicPacket.{g,h,j,t,z,d} w x) (μ : Measure G) [μ.IsHaarMeasure] : Prop where
  | mk (_ : NonarchimedeanGroup D.H) (_ : SigmaCompactSpace D.H)
    (_ : D.ν.Regular) (_ : D.ν.IsMulRightInvariant)
    (ψ : UnitaryAdditiveCharacter F) (O : Type o) (_ : Fintype O) (R : Type p) (_ : Fintype R)
    (w' : R → WhittakerDatum F D.H)
    (A : GermModel.{g,i,v,o,k} ψ μ Q.characters O)
    (B : GermModel.{h,j,z,p,l} ψ D.ν D.packet.characters R)
    (_ : ContinuousSMul G A.Y) (_ : SMulCommClass G F A.Y)
    (_ : ContinuousSMul D.H B.Y) (_ : SMulCommClass D.H F B.Y)
    (a₀ : O) (E : WeilData ψ A.β B.β) (pair : O → ℂ)
    (m m' : ℕ) (f : A.Y → Fin m → F) (f' : B.Y → Fin m' → F)
    (J : Type u) (X : J → OrbitRow μ A.Y) (Z : J → OrbitRow D.ν B.Y)
    (rank : ℕ) (q₀ : J) (c : Fˣ) (L : GermBracket F A.Y) (L' : GermBracket F B.Y) :
    A.OrbitFiber f → B.OrbitFiber f' →
    GermModel.Lattices.{g,i,v,o,k,r} A a₀ w.U w.χ →
    (∀ a, GermModel.Lattices.{h,j,z,p,l,b} B a (w' a).U (w' a).χ) →
    E.Kottwitz → pair a₀ = 1 →
    (letI := IsModuleTopology.isTopologicalAddGroup F A.Y
     letI := IsModuleTopology.isTopologicalAddGroup F B.Y
     CosetVolumes X Z ∧
     CosetIntegrals X Z A.dY.measure (isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg)
       B.dY.measure (isSelfDualBicharacter_pairingCharacter ψ B.symm B.nondeg) (E.Δw / E.Δopp)⁻¹) →
    Module.finrank F A.Y = A.D.dim + rank → Module.finrank F B.Y = B.D.dim + rank →
    OrbitalNeighborhoods X Z F A.e B.e A.D.dim B.D.dim D.matching →
    Tendsto (fun n : ℕ => ((c : F) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius c‖ < 1 →
    (letI := L.ring
     letI := L.algebra
     letI := L'.ring
     letI := L'.algebra
     ∀ᶠ n : ℕ in atTop, ∃ j, (X q₀).SquareShift (X j) A.D.dim (c ^ n) ∧
       (Z q₀).SquareShift (Z j) B.D.dim (c ^ n)) →
    A.SectionLaw f (X q₀) c (fun a => normalizedNilpotentFactor E.Δw E.Δopp (pair a)) →
    B.SectionLaw f' (Z q₀) c (fun _ => 1) →
    EndoscopicPacket.Sections Q D μ

/-- The proper endoscopic inference with quotient measures, local sections,
coset matching and the two root-space Kottwitz identities. -/
def ProperSectionsStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] [μ.IsMulRightInvariant]
    (w : WhittakerDatum F G) {P : FiniteParameter F} {S : Type s} [Group S] [Fintype S]
    (C : P.Components S) (Q : SmoothPacket.{0,g,i,s,v,e} w C)
    (A : ProperPackets.{g,h,j,t,z,d} w P), P.L.Algebraic →
    (∀ x : P.centralizer, P.Proper x → ∀ D ∈ A.packets x,
      EndoscopicPacket.Sections.{g,i,s,v,e,h,j,t,z,d,o,p,k,l,r,b,u} Q D μ) →
    1 < Fintype.card Q.I →
    (∀ x : P.centralizer, P.Proper x → ∀ D ∈ A.packets x, D.ECR2 Q μ) →
    (∀ x : P.centralizer, P.Proper x → ∀ D ∈ A.packets x, D.LowerStrong) →
    SmoothConjecture w Q

end Langlands.Endoscopy.Generic
