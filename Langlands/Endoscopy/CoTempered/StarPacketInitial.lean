import Langlands.Endoscopy.CoTempered.StarPacketB
import Langlands.Endoscopy.CoTempered.StarShape
import Langlands.Endoscopy.CoTempered.InitialJacquet
import Langlands.Endoscopy.CoTempered.InitialPeel
import Langlands.Endoscopy.CoTempered.InitialRecovery
import Langlands.Endoscopy.ECR.PreviousDerivative
import Langlands.Endoscopy.Parameter.BlockRealization
import Langlands.Endoscopy.Parameter.WeilSpectrum

/-! # The initial packet case of the scalar equation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet ECR
open Langlands.LocalFactor CommonClosure
open scoped Classical

universe u g r i o w t v k a l h f

section
variable {U : Type a}
open Aubert.General

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    (Y : F.TopologicalData) {G : Type g} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (C : letI := Y.topology; ClassicalParabolics F.Carrier G) (π₀ : SmoothRep.{0,g,r} ℂ G)
    (m : ℕ) (s : ℝ) (z : U →₀ ℕ)

/-- If the rank has no such parabolic its derivative is the empty sum.
Otherwise use a finite expansion in actual Jacquet multiplicities. -/
def JacquetExpansion : Prop :=
  letI := Y.topology
  let MaxP := fun P => Maximal (fun Q => Q ∈ C.parabolic ∧ Q ≠ ⊤) P
  ((∀ P (hP : MaxP P), (C.levi P hP).k ≠ m) ∧ z = 0) ∨
    ∃ (P : Subgroup G) (hP : MaxP P),
      let L := C.levi P hP
      L.k = m ∧
      ∃ (ρ : GeneralLinear.SupercuspidalRep.{u,r} (F := F.Carrier) (n := L.k)),
        IsUnitarizable ρ.obj.representation ∧
        ∃ (I : Type h) (b : Finset I) (j : I → U) (τ : I → SmoothRep.{0,g,r} ℂ L.H) (n : I → ℕ),
          z = ∑ i ∈ b, Finsupp.single (j i) (n i) ∧
          ∀ i ∈ b,
            let J := (normalizedJacquetFunctor L.U L.M L.closed L.decomp.levi_le_normalizer).obj π₀
            let W := (Y.segmentFactor ρ.obj s).representation
            let V := (Representation.tprod (W.comp (MonoidHom.fst _ L.H))
              ((τ i).representation.comp (MonoidHom.snd (GeneralLinear L.k F.Carrier) _))).comp
                L.equiv.toMonoidHom
            HasJordanHolderMultiplicity J.obj (Rep.of V) (n i)

end

section
open Finsupp
variable {W : Type w} {U : Type a}

/-- The singleton at the positive half-integral or integral exponent `(d-1)/2`. -/
def halfPoint (c : W) (d : ℕ) : W × ℤ × ℕ := (c,(d : ℤ)-1,1)

/-- `emb` asserts an embedding into the induction of the opposite factors
in the indicated order, with a fixed tempered representation at the end. -/
structure HalfPull (D' : W → ℕ → Module.End ℕ (U →₀ ℕ))
    (emb : U → List (W × ℤ × ℕ) → Prop) : Prop where
  swap : ∀ q l r b c (y d : ℕ), 2 ≤ d → d-1 ≤ y →
    emb q (l ++ (c,(y : ℤ),y+1) :: halfPoint b d :: r) →
    emb q (l ++ halfPoint b d :: (c,(y : ℤ),y+1) :: r)
  remove : ∀ q l b d, 2 ≤ d → emb q (halfPoint b d :: l) →
    ∃ p, single p 1 ≤ D' b d (single q 1) ∧ emb p l

end

/-- Keep the Weil label, twice the exponent and the Deligne length. -/
def recordSegment {W : Type w} {Λ : Type l} (f : Λ → W) (s : HalfSegment Λ) : W × ℤ × ℕ :=
  (f s.ρ, s.mid, s.len.val)

private theorem parameterNA (G : Type g) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] :
    NonarchimedeanGroup G where
  is_nonarchimedean := by
    intro U hU
    obtain ⟨K,_,hK⟩ := ((Topology.LocallyProfiniteProof.vanDantzig G).mp
      Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨K,hK⟩

variable {W : Type w} [DecidableEq W] {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
  {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
  (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
  (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)

local notation "Y₀" => fieldData c.X.D.factors.F c.X.D.factors.E

/-- Derivative, standard module and induction rules at the inducing packet.
The expansion is required only for the indicated negative exponents. -/
structure InitialTableInputs where
  A : Equiv.Perm (TableIrr B)
  D' : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)
  I : W → Module.End ℕ (TableIrr B →₀ ℕ)
  res : TableIrr B → T.system.Rep
  seg : TableIrr B → Multiset (W × ℤ × ℕ)
  dual : ∀ b d, 2 ≤ d → AubertDerivative A (T.jac b d) (D' b d)
  even : ∀ b d, 2 ≤ d → (b,d) ∈ c.X.φ₀ → 2 ≤ c.X.φ₀.count (b,d) →
      Even (c.X.φ₀.count (b,d)) → T.system.deriv b d D.occ = none →
      Nonempty (PreviousDerivative (T.jac b d) (T.spectrum.code D.occ) (c.X.φ₀.count (b,d)))
  expansion : letI := (Y₀).topology
              letI := parameterNA c.X.D.G₀
              ∀ b d, 2 ≤ d → (b,d) ∈ c.X.φ₀ →
                JacquetExpansion.{u,g,r,max (r+1) g v,f} Y₀ P c.X.D.π₀ (c.X.dim b)
                  (-(((d : ℝ)-1)/2)) (D' b d (Finsupp.single (A (T.spectrum.code D.occ)) 1))
  standard : InitialStandardStep T.system T.spectrum.code A D' I res seg
  zero : ∀ b ∈ initialOnes c.X.φ₀,
    InitialZero T.system T.spectrum.code (T.jac b 1) b ∧
    AubertDerivative A (T.jac b 1) (D' b 1) ∧
    ∀ t, PairRestriction T.system T.spectrum.code t (I b) (Multiset.replicate 2 (b,1))
  rankOne : ∀ b ∈ initialGaps c.X.φ₀,
    AubertDerivative A (I b) (I b) ∧
    InitialRankOne T.system T.spectrum.code A b (T.jac b 1) (I b)

/-- The ambient Aubert row with the block coordinates of the marked summand. -/
structure InitialAmbientRow where
  row : B.AubertRow D.I c.key
  assigned : row.Assigned D.dual
  good : (B.P row.swap.original).bad = 0
  index : (B.P c.key).I ≃ (B.P row.swap.original).I
  generator : ∀ j, row.swap.quotient ((B.P c.key).family.centralRelations.mkQ (e j)) =
    (B.P row.swap.original).family.centralRelations.mkQ (e (index j))
  base : (B.P c.key).I → W
  keeps : ∀ j, base (c.pres.keep j) = c.blocks.label j
  inserts : ∀ j s, base (c.pres.places (.inr (j,s))) = c.X.block
  label : ∀ j, T.L.label row.swap.original (index j) =
    (base j, B.C.arthurDim ((B.P c.key).block j))
  faithful : ∀ j j', T.L.label row.swap.original j = T.L.label row.swap.original j' →
    (B.P row.swap.original).block j = (B.P row.swap.original).block j'
  fixed : ∀ j, D.I.dual (D.basis (base j)) = D.basis (base j)
  middle : ∀ j, ¬Even (B.C.arthurDim ((B.P c.key).block j)) →
    (row.weights j).middle = {D.basis (base j)}

namespace InitialAmbientRow
variable {c T D} (E : InitialAmbientRow c T D)

/-- The tempered occurrence assigned to the ambient member. -/
abbrev occ : TableOcc B :=
  ⟨E.row.swap.original,E.row.swap.tempered,E.good,E.assigned.choose.symm c.T.ambientOcc⟩
end InitialAmbientRow

variable (H : InitialTableInputs.{u,g,r,i,o,w,t,v,k,a,l,h,f} c P T D)

abbrev initialInducingCode : TableIrr B :=
  ⟨(B.P c.pres.residual).group,(B.packet c.pres.residual).label c.T.inducingOcc⟩

abbrev initialAmbientCode : TableIrr B :=
  ⟨(B.P c.key).group,(B.packet c.key).label c.T.ambientOcc⟩

local notation "q₀" => initialInducingCode c
local notation "qπ" => initialAmbientCode c

/-- Additional comparisons for a GL block of the same type. The opposite
embedding rules are used at odd length, the half-integral pull at even length. -/
structure InitialSameTable where
  E : InitialAmbientRow c T D
  aubert : ∀ σ : TableOcc B, σ = D.occ ∨ σ = E.occ → H.A σ.code =
    ⟨(B.P σ.key).group,D.dual.dual _ ((B.packet σ.key).label σ.occ)⟩
  good : ¬Even c.X.D.b → (B.P c.T.τ).bad = 0
  residual : ¬Even c.X.D.b → TableOcc.code (H.res qπ) =
    ⟨(B.P c.T.τ).group,(B.packet c.T.τ).label c.T.residualOcc⟩
  label : ∀ j : (B.P c.T.τ).I, ¬Even c.X.D.b → HEq c.X.D.eτ (some j) →
    T.L.label c.T.τ j = (c.X.block,1)
  faithful : ¬Even c.X.D.b → ∀ j j', T.L.label c.T.τ j = T.L.label c.T.τ j' →
    (B.P c.T.τ).block j = (B.P c.T.τ).block j'
  f : Λ → W
  weil : f c.mark.ρ = c.X.block
  inducing : H.seg q₀ = c.mark.hnt.m₀.map (recordSegment f)
  ambient : ¬Even c.X.D.b → H.seg qπ =
    (c.mark.hnt.m₀.hnt c.mark.ρ c.X.D.factors.a c.X.D.factors.b).map (recordSegment f)
  emb : TableIrr B → List (W × ℤ × ℕ) → T.system.Rep → Prop
  opposite : ¬Even c.X.D.b → InitialOpposite H.D' H.res H.seg emb
  half : Even c.X.D.b → ¬(∃ d, (c.X.block,d) ∈ c.X.φ₀ ∧ c.X.D.b ≤ d) →
    0 < (c.X.D.b - lowerNeighbor c.X.φ₀ c.X.block c.X.D.b)/2 →
    ∃ pull, HalfPull H.D' pull ∧ pull qπ (List.ofFn (recordSegment f ∘ c.mark.hnt.induced.seg))
  zero : ¬Even c.X.D.b → (c.X.block,1) ∉ c.X.φ₀ →
    InitialZero T.system T.spectrum.code (T.jac c.X.block 1) c.X.block ∧
    AubertDerivative H.A (T.jac c.X.block 1) (H.D' c.X.block 1) ∧
    ∀ t, PairRestriction T.system T.spectrum.code t (H.I c.X.block)
      (Multiset.replicate 2 (c.X.block,1))
  rankOne : ¬Even c.X.D.b → (∀ d, (c.X.block,d) ∉ c.X.φ₀) →
    AubertDerivative H.A (H.I c.X.block) (H.I c.X.block) ∧
    InitialRankOne T.system T.spectrum.code H.A c.X.block (T.jac c.X.block 1) (H.I c.X.block)

open Matrix
local notation "O₀" => c.mark.ordinary
local notation "qᵢ" => H.A (T.spectrum.code D.occ)

/-- Ordinary packet and segment coordinates on the inducing row. Each
identification uses an actual occurrence among the original Weil labels. -/
structure InitialOrdinaryRow where
  row : (H.res qᵢ).key = (O₀).key
  presented : B.Presents (O₀).key
  tempered : ∀ i : (B.P (O₀).key).I, ∃ j : (B.P c.pres.residual).I,
    (T.L.label (O₀).key i).1 = c.blocks.label j ∧ 0 < (T.L.label (O₀).key i).2 ∧
    ∀ w d, trace ((B.block (O₀).key.G (O₀).key.field_eq ((B.P (O₀).key).block i)).val
      ((w,d),1)).val = trace ((c.blocks.block j).φ.val ((O₀).coord.move w,1)).val *
        trace (GlobalGL.arthurHom (T.L.label (O₀).key i).2.toPNat' d).val
  f : Λ → W
  inducing : H.seg qᵢ = c.mark.hnt.m₀.map (recordSegment f)
  attached : ∀ s ∈ c.mark.hnt.m₀, ∃ j : (B.P c.pres.residual).I,
    f s.ρ = c.blocks.label j ∧ ∀ w, trace ((O₀).weil s.ρ w).val =
      trace ((c.blocks.block j).φ.val (w,1)).val

/-- The implication needed at `StarPacketSteps.initial`, conditional on
parameter results and the representation data on a single Jacquet table. -/
def StarPacketInitialStatement : Prop :=
  StarShapeStatement.{u,g,r,i,o,w,t,v,k} → DirectSumLStatement.{u} →
  WeilSpectrumStatement.{u,u} →
  ∀ {W : Type w} [DecidableEq W] {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
    (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L),
    B.Presents c.pres.residual → T.Previous →
    ∀ (H : InitialTableInputs.{u,g,r,i,o,w,t,v,k,a,l,h,f} c P T D),
    InitialOrdinaryRow c P T D H →
    (B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) → Nonempty (InitialSameTable c P T D H)) →
    c.X.Almost P → c.X.D.Equation

end Langlands.Endoscopy.CoTempered
