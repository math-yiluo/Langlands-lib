import Langlands.Endoscopy.CoTempered.Initial.Shape
import Langlands.Endoscopy.CoTempered.Initial.Table
import Langlands.Endoscopy.CoTempered.InitialWeilMatchProof

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet ECR
open Langlands.LocalFactor CommonClosure Langlands.VirtualRepresentation.Weil ExactCoefficients
open scoped Classical

universe u g r i o w t v k a l h f

variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
  {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
  (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
  (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)

local notation "F₀" => c.X.D.factors
local notation "Y₀" => fieldData c.X.D.factors.F c.X.D.factors.E
local notation "G₀" => weilSubgroup c.X.D.factors.F c.X.D.factors.E

variable (H : InitialTableInputs c P T D)

theorem tableTwists (hp : T.Previous) (hπ : c.X.Almost P) :
    standardTwists (T.system.param (H.res (H.A (T.spectrum.code D.occ))))
      (H.seg (H.A (T.spectrum.code D.occ))) =
      initialTwists c.X.φ₀ (initialPositive c.X.φ₀) := by
  have hr := initialTableReduced c P T D hp H.A H.D' H.dual H.even H.expansion hπ
  have hpar : T.system.param D.occ = c.X.φ₀ := D.param
  rw [← hpar]
  refine standardTwists_recovery (D := T.jac) H.standard D.occ ?_ hr ?_
  · rw [hpar]
    refine ⟨T.initialCriterion,
      (checkFullCoefficients T.system T.spectrum.code T.jac T.initialTop).1,
      fun b hb => (H.zero b hb).1,?_,fun b hb => (H.zero b hb).2.2,
      fun b hb => (H.rankOne b hb).1,fun b hb => (H.rankOne b hb).2⟩
    intro b hb d hd
    by_cases h1 : d = 1
    · subst d
      exact (H.zero b hb).2.1
    exact H.dual b d (by omega)
  · rw [hpar]
    exact fun b d h1 hd => Nat.odd_iff.mpr (c.lengthParity b d 1 hd h1)

structure InitialBases where
  σ : LRep nonarchimedean G₀ (F₀).h
  value : ∀ w, σ.val (w,1) = (F₀).ρ w
  trivial : ∀ x : SL₂, σ.val (1,x) = 1
  temp : TemperedL σ
  dual : IsConjugateSelfDual (match (F₀).lift with
    | none => ConjugationData.untwisted _
    | some s => s.lData) σ.val
  ρ : ∀ b, LRep nonarchimedean G₀ (c.X.dim b)
  second : ∀ b (x : SL₂), (ρ b).val (1,x) = 1
  block : ∀ b d, (b,d) ∈ c.X.φ₀ → TemperedL (ρ b) ∧
    IsConjugateSelfDual (match (F₀).lift with
      | none => ConjugationData.untwisted _
      | some s => s.lData) (ρ b).val ∧
    (matrixObject ((ρ b).val.comp (MonoidHom.inl G₀ SL₂))).IsIrreducible ∧
    matrixConstituents ((ρ b).val.comp (MonoidHom.inl G₀ SL₂)) = {c.blocks.basis b}

variable (U : InitialBases c)

def InitialArthurMatrix : Prop :=
  ∃ (n : ℕ) (j : Fin n ≃ (B.P c.pres.residual).I)
    (e : (Σ i, (Fin (c.X.dim (c.blocks.label (j i))) × Fin ((1 : ℕ+) : ℕ)) ×
        Fin (B.C.arthurDim ((B.P c.pres.residual).block (j i)))) ≃ Fin (F₀).n) (g : ComplexGL (F₀).n),
    ∀ t : ASource nonarchimedean G₀, g.val * ((F₀).ψ₀.val t).val =
      Matrix.reindex e e (Matrix.blockDiagonal' fun i =>
        arthurBlock (U.ρ (c.blocks.label (j i))) 1
          ⟨_, B.C.arthurPos ((B.P c.pres.residual).block (j i))⟩ t) * g.val

set_option maxHeartbeats 800000 in
theorem tableFactorsOfShape (hA : ArthurBlocksStatement.{u})
    (hart : InitialFamilyShape (F₀).F (F₀).E (associatedArtinRep (F₀).ψ₀) U.ρ
      (initialStrings c.X.φ₀))
    (hp : T.Previous) (hπ : c.X.Almost P)
    (hstd : InitialFamilyShape (F₀).F (F₀).E (F₀).φπ₀ U.ρ
      (standardTwists (T.system.param (H.res (H.A (T.spectrum.code D.occ))))
        (H.seg (H.A (T.spectrum.code D.occ))))) :
    ∃ Z : InitialFactorData F₀ c.X.φ₀, Nonempty (InitialWeilData Z c.X.block) := by
  rw [tableTwists c P T D H hp hπ] at hstd
  have hgl := shapeGL_of_factors hA F₀ c.X.gl U.σ U.value
  have htriv : ∀ x : SL₂, (match (F₀).lift with
      | none => U.σ | some s => s.conjugateL U.σ).val (1,x) = 1 := by
    intro x
    cases (F₀).lift with
    | none => exact U.trivial x
    | some s =>
      change U.σ.val (s.action 1,x) = _
      rw [map_one,U.trivial]
  have he : U.σ.val.comp (MonoidHom.inl G₀ SL₂) = (F₀).ρ := MonoidHom.ext U.value
  have hs : (matrixObject (U.σ.val.comp (MonoidHom.inl G₀ SL₂))).IsIrreducible := by
    rw [he]
    exact (F₀).simpleρ
  let Z : InitialFactorData F₀ c.X.φ₀ := ⟨_,c.X.dim,U.ρ,htriv,U.second,by
    cases hl : (F₀).lift <;> rw [hl] at hgl <;> exact hgl,hart,hstd⟩
  refine ⟨Z,⟨⟨U.σ,?_,U.trivial,U.temp,?_,hs,?_⟩⟩⟩
  · dsimp only [Z]
    cases (F₀).lift <;> rfl
  · have h := U.dual
    cases hl : (F₀).lift <;> rw [hl] at h <;> exact h
  intro b d hd
  obtain ⟨ht,hu,hi,hc⟩ := U.block b d hd
  refine ⟨ht,?_,hi,?_⟩
  · cases hl : (F₀).lift <;> rw [hl] at hu <;> exact hu
  exact initialWeilMatch c.blocks.basis hs hi (by rw [he]; exact c.blocks.gl) hc

theorem tableFactors (hA : ArthurBlocksStatement.{u}) (hM : InitialArthurMatrix c U)
    (hp : T.Previous) (hπ : c.X.Almost P)
    (hstd : InitialFamilyShape (F₀).F (F₀).E (F₀).φπ₀ U.ρ
      (standardTwists (T.system.param (H.res (H.A (T.spectrum.code D.occ))))
        (H.seg (H.A (T.spectrum.code D.occ))))) :
    ∃ Z : InitialFactorData F₀ c.X.φ₀, Nonempty (InitialWeilData Z c.X.block) := by
  have hart : InitialFamilyShape (F₀).F (F₀).E (associatedArtinRep (F₀).ψ₀) U.ρ
      (initialStrings c.X.φ₀) := by
    obtain ⟨n,j,e,g,hg⟩ := hM
    rw [c.blocks.blocks, ofFamily, ← Multiset.map_univ_val_equiv j, Multiset.map_map]
    exact shapeArthur_of_blocks hA (F₀).ψ₀ U.ρ (fun i => c.blocks.label (j i))
      (fun i => ⟨_,B.C.arthurPos ((B.P c.pres.residual).block (j i))⟩) e g hg
  exact tableFactorsOfShape c P T D H U hA hart hp hπ hstd

theorem parameterCheck (hA : ArthurBlocksStatement.{u}) (hM : InitialArthurMatrix c U)
    (hp : T.Previous)
    (hstd : InitialFamilyShape (F₀).F (F₀).E (F₀).φπ₀ U.ρ
      (standardTwists (T.system.param (H.res (H.A (T.spectrum.code D.occ))))
        (H.seg (H.A (T.spectrum.code D.occ)))))
    (hT : TensorBlocksStatement.{u}) (hB : BlockGammaStatement.{u,u})
    (hs : WeilSpectrumStatement.{u,u}) (hL : BlockLambdaStatement.{u})
    (Z : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
      ∃ z : SameTypeData c.X P, z.Matches c.mark.hnt) :
    c.X.Almost P → c.X.D.Equation := by
  intro hπ
  obtain ⟨F,⟨Y⟩⟩ := tableFactors c P T D H U hA hM hp hπ hstd
  exact checkPacket c P hT hB hs hL F Y Z hπ

end Langlands.Endoscopy.CoTempered
