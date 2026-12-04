import Langlands.Covering.KazhdanPatterson.KPCuspidalSegmentDuality
import Langlands.Covering.KazhdanPatterson.KPSegmentContragredientStatement
import Langlands.Covering.KazhdanPatterson.KPSegmentInductionDuality
import Langlands.Representation.Classification.AdmissibleConstituentDuality
import Langlands.Representation.Classification.CanonicalConstituents
import Langlands.Representation.Classification.HeadTargetTransport
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle
import Langlands.Covering.KazhdanPatterson.KPSegmentSocleHeadProof

/-! # The contragredient formulas for a cuspidal segment

Kaplan, Lapid and Zou, Proposition 7.2, identifies the contragredient of the ascending
product of a segment `Δ` at a central character `ω` with the descending product of the dual
segment `Δ^∨` at `ω⁻¹`, and takes `Z(Δ)_ω` and `L(Δ)_ω` to `Z(Δ^∨)_{ω⁻¹}` and `L(Δ^∨)_{ω⁻¹}`.
This module proves these formulas, in the form `KPSegmentContragredientFormulas`, from the
first part of the proposition (`KPSegmentSocleHeadStatement`, proved as `kpSegmentSocleHead`)
applied to the dual segment, and concludes `KPSegmentContragredientStatement`.

The tactics `kp_expand_aux_proofs`, `kp_normalize_at` and `kp_normalize_goal` replace goal and
hypothesis types by definitionally equal ones: they unfold the auxiliary proof lemmas that
elaboration creates for instance arguments, and rewrite the fields of `KPSegment.contragredient x`
that agree with those of `x`. The kernel checks every resulting proof. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Classification
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u v

open Lean Meta in
/-- Replace each application of an auxiliary proof lemma `_proof_n` in `e` by the
beta-reduced body of that lemma, repeatedly. The result is definitionally equal
to `e`. -/
def kpExpandAuxProofs (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let e ← instantiateMVars e
  let e ← Core.transform e (pre := fun e => do
    match e.getAppFn with
    | .const nm lvls =>
      let isAux := match nm with
        | .str _ s => s.startsWith "_proof_"
        | _ => false
      if isAux then
        match env.find? nm with
        | some (.thmInfo info) =>
          let v := info.value.instantiateLevelParams info.levelParams lvls
          return .visit (v.beta e.getAppArgs)
        | _ => return .continue
      else return .continue
    | _ => return .continue)
  Core.betaReduce e

open Lean Meta Elab Tactic in
/-- Expand auxiliary proof lemmas in the goal and in every hypothesis. -/
elab "kp_expand_aux_proofs" : tactic => withMainContext do
  let mut g ← getMainGoal
  let tgt ← kpExpandAuxProofs (← g.getType)
  g ← g.replaceTargetDefEq tgt
  for d in (← g.getDecl).lctx do
    if d.isImplementationDetail then continue
    let ty ← kpExpandAuxProofs d.type
    if ty != d.type then
      g ← g.replaceLocalDeclDefEq d.fvarId ty
  replaceMainGoal [g]

open Lean Meta in
/-- Replace the fields `rank`, `rank_pos`, `exponent`, `length`, `length_pos` and the derived
`degree` and `shape` of `KPSegment.contragredient x` by the same fields of `x`. Each replacement
is definitionally equal to the original term. -/
def kpNormalizeContragredientFields (e : Expr) : MetaM Expr :=
  Core.transform e (post := fun e => do
    match e.getAppFn with
    | .const nm lvls =>
      if [``KPSegment.rank, ``KPSegment.rank_pos, ``KPSegment.exponent, ``KPSegment.length,
          ``KPSegment.length_pos, ``KPSegment.degree, ``KPSegment.shape].contains nm then
        let args := e.getAppArgs
        if args.size == 11 then
          let x := args[10]!
          if x.isAppOfArity ``KPSegment.contragredient 11 then
            return .done (mkAppN (.const nm lvls) x.getAppArgs)
      return .continue
    | _ => return .continue)

open Lean Meta in
/-- Expand auxiliary proof lemmas, normalize the fields of contragredient segments and
beta-reduce. -/
def kpNormalizeExpr (e : Expr) : MetaM Expr := do
  let e ← kpExpandAuxProofs e
  let e ← kpNormalizeContragredientFields e
  Core.betaReduce e

open Lean Meta Elab Tactic in
/-- Apply `kpNormalizeExpr` to the types of the given hypotheses. -/
elab "kp_normalize_at" hs:(ppSpace colGt ident)* : tactic => withMainContext do
  let fvarIds ← hs.mapM fun h => getFVarId h
  let mut g ← getMainGoal
  for fvarId in fvarIds do
    let ty ← kpNormalizeExpr (← instantiateMVars (← fvarId.getType))
    g ← g.replaceLocalDeclDefEq fvarId ty
  replaceMainGoal [g]

open Lean Meta Elab Tactic in
/-- Apply `kpNormalizeExpr` to the goal. -/
elab "kp_normalize_goal" : tactic => withMainContext do
  let g ← getMainGoal
  let g ← g.replaceTargetDefEq (← kpNormalizeExpr (← g.getType))
  replaceMainGoal [g]

section Generic

variable {A : Type*} [CommGroup A] {G : Type*} [Group G] {t : TopologicalSpace G}
  {hTG : IsTopologicalGroup G} {ι : A →* G} {ε : FaithfulCoefficientCharacter A}

/-- Smooth duality takes the irreducible socle of an admissible genuine representation `P`
to the irreducible socle of any `Pa` whose irreducible socle is the irreducible head of a
representation `Pv` isomorphic to the contragredient of `P`. -/
theorem GenuineSmoothRep.isIrreducibleSocle_contragredient_of_swap (hG : CompactOpenCofinal G)
    {P Z : GenuineSmoothRep.{_, _, v} ι ε} {Pv Pa Y : GenuineSmoothRep.{_, _, v} ι ε.inverse}
    (hP : P.obj.IsAdmissible) (e : P.contragredient ≅ Pv)
    (hZ : IsIrreducibleSocle P.obj.representation Z.obj.representation)
    (hYa : IsIrreducibleSocle Pa.obj.representation Y.obj.representation)
    (hYv : IsIrreducibleHead Pv.obj.representation Y.obj.representation) :
    IsIrreducibleSocle Pa.obj.representation Z.contragredient.obj.representation := by
  have hZ' : IsIrreducibleHead Pv.obj.representation Z.contragredient.obj.representation :=
    IsIrreducibleHead.of_equiv (SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso e))
      (hZ.admissible_contragredient hG hP)
  obtain ⟨eY⟩ := hYv.nonempty_headEquiv
  obtain ⟨eZ⟩ := hZ'.nonempty_headEquiv
  exact hYa.of_targetEquiv (eY.symm.trans eZ)

/-- Smooth duality takes the irreducible head of an admissible genuine representation `P`
to the irreducible head of any `Pa` whose irreducible head is the irreducible socle of a
representation `Pv` isomorphic to the contragredient of `P`. -/
theorem GenuineSmoothRep.isIrreducibleHead_contragredient_of_swap (hG : CompactOpenCofinal G)
    {P L : GenuineSmoothRep.{_, _, v} ι ε} {Pv Pa Y : GenuineSmoothRep.{_, _, v} ι ε.inverse}
    (hP : P.obj.IsAdmissible) (e : P.contragredient ≅ Pv)
    (hL : IsIrreducibleHead P.obj.representation L.obj.representation)
    (hYa : IsIrreducibleHead Pa.obj.representation Y.obj.representation)
    (hYv : IsIrreducibleSocle Pv.obj.representation Y.obj.representation) :
    IsIrreducibleHead Pa.obj.representation L.contragredient.obj.representation := by
  have hL' : IsIrreducibleSocle Pv.obj.representation L.contragredient.obj.representation :=
    IsIrreducibleSocle.of_equiv (SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso e))
      (hL.admissible_contragredient hG hP)
  obtain ⟨eY⟩ := hYv.nonempty_socleEquiv
  obtain ⟨eL⟩ := hL'.nonempty_socleEquiv
  exact hYa.of_targetEquiv (eY.trans eL.symm)

end Generic

section Clauses

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)

local notation "σ" => (fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))
local notation "B" => Δ.val.shape
local notation "κ" => (fun i : Fin (BlockShape.length B) => K (BlockShape.size B i))
local notation "Dᵢ" => (fun i : Fin (BlockShape.length B) => D (BlockShape.size B i))
local notation "s₀" => Δ.val.degree
local notation "V" => Δ.val.contragredient

set_option maxHeartbeats 200000 in
/-- The reverse-product clause: the dual of the ascending product of `Δ` is the
descending product of the dual segment, at the inverse central character. -/
theorem KPCuspidalSegment.reverseClause :
    ∀ ω : Subgroup.center (σ s₀).Extension →* ℂˣ,
      letI := (D s₀).topology
      letI := (D s₀).isTopologicalGroup
      ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) (σ s₀)
          (MonoidHom.id (rootsOfUnity n F)) ((B).leviEmbedding F))
        (τ : KPGenuineLeviSmoothRep.{u, u} (σ s₀) (D s₀).topology ε B),
        IsGenuineMetaplecticTensorProduct B n (σ s₀) hn (D s₀) ε κ H c m hA Dᵢ
          Δ.val.length_pos Δ.val.factors ω τ →
        ∃ τv : KPGenuineLeviSmoothRep.{u, u} (σ s₀) (D s₀).topology ε.inverse B,
          IsGenuineMetaplecticTensorProduct B n (σ s₀) hn (D s₀) ε.inverse κ H c m hA Dᵢ
            Δ.val.length_pos (V).factorsDown ω⁻¹ τv ∧
          Nonempty (((kpNormalizedInduction (σ s₀) (D s₀) hn ε B).obj τ).contragredient ≅
            (kpNormalizedInduction (σ s₀) (D s₀) hn ε.inverse B).obj τv) := by
  intro ω m τ hτ
  have h := Δ.val.ascendingInductionContragredient hn hA K H c D ε m ω τ Δ.base_isAdmissible
    Δ.property.1.1 hτ
  kp_expand_aux_proofs
  exact h

set_option maxHeartbeats 400000 in
/-- The socle clause: if the dual segment has swapped constituents, smooth duality takes
the socle of the ascending product of `Δ` to the socle of the ascending product of the
dual segment, at the inverse central character. -/
theorem KPCuspidalSegment.socleClause
    (hswap : ∀ (m : NormalizedTwoCocycle.MapData
          (blockLeviCocycle (V).shape (fun i => K ((V).shape.size i)) H c)
          (σ (V).degree) (MonoidHom.id (rootsOfUnity n F)) ((V).shape.leviEmbedding F))
        (ω : Subgroup.center (σ (V).degree).Extension →* ℂˣ)
        (τ τ' : letI := (D (V).degree).topology;
          GenuineSmoothRep.{u, u, u}
            (leviPreimageCoefficientInclusion (V).shape (σ (V).degree)) ε.inverse),
        IsGenuineMetaplecticTensorProduct (V).shape n (σ (V).degree) hn (D (V).degree)
          ε.inverse (fun i => K ((V).shape.size i)) H c m hA (fun i => D ((V).shape.size i))
          (V).length_pos (V).factors ω τ →
        IsGenuineMetaplecticTensorProduct (V).shape n (σ (V).degree) hn (D (V).degree)
          ε.inverse (fun i => K ((V).shape.size i)) H c m hA (fun i => D ((V).shape.size i))
          (V).length_pos (V).factorsDown ω τ' →
        letI := (D (V).degree).topology
        ∃ Z : GenuineSmoothRep.{u, u, u} (inl (σ (V).degree)) ε.inverse,
          IsIrreducibleSocle
            ((kpNormalizedInduction (σ (V).degree) (D (V).degree) hn ε.inverse
              (V).shape).obj τ).obj.representation Z.obj.representation ∧
          IsIrreducibleHead
            ((kpNormalizedInduction (σ (V).degree) (D (V).degree) hn ε.inverse
              (V).shape).obj τ').obj.representation Z.obj.representation) :
    ∀ ω : Subgroup.center (σ s₀).Extension →* ℂˣ,
      letI := (D s₀).topology
      letI := (D s₀).isTopologicalGroup
      ∀ Z : KPGenuineSmoothRep.{u, u} (σ s₀) (D s₀).topology ε,
        IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z →
        IsKPSegmentSocle hn hA K H c D ε.inverse (V) ω⁻¹ Z.contragredient := by
  intro ω Z hZ
  have hrev := Δ.reverseClause hn hA K H c D ε
  have hasc := (V).exists_ascendingTensor_of_descending hn hA K H c D ε.inverse
  have hadm := Δ.val.ascendingInduction_isAdmissible hn hA K H c D ε
  have hbase := Δ.base_isAdmissible
  have hG := kpCover_compactOpenCofinal (σ s₀) (D s₀)
  kp_expand_aux_proofs
  kp_normalize_at hasc hswap
  obtain ⟨m, τ, hτ, hZ⟩ := hZ
  have h1 := hrev ω m τ hτ
  obtain ⟨τv, hv, ⟨e⟩⟩ := h1
  have h2 := hasc m ω⁻¹ τv hv
  obtain ⟨τa, hτa⟩ := h2
  have hP := hadm m ω τ hbase hτ
  have h3 := hswap m ω⁻¹ τa τv hτa hv
  obtain ⟨Y, hYa, hYv⟩ := h3
  have hfin := GenuineSmoothRep.isIrreducibleSocle_contragredient_of_swap hG hP e hZ hYa hYv
  unfold IsKPSegmentSocle
  kp_normalize_goal
  exact ⟨m, τa, hτa, hfin⟩

set_option maxHeartbeats 400000 in
/-- The head clause: if the dual segment has swapped constituents, smooth duality takes
the cosocle of the ascending product of `Δ` to the cosocle of the ascending product of the
dual segment, at the inverse central character. -/
theorem KPCuspidalSegment.headClause
    (hswap : ∀ (m : NormalizedTwoCocycle.MapData
          (blockLeviCocycle (V).shape (fun i => K ((V).shape.size i)) H c)
          (σ (V).degree) (MonoidHom.id (rootsOfUnity n F)) ((V).shape.leviEmbedding F))
        (ω : Subgroup.center (σ (V).degree).Extension →* ℂˣ)
        (τ τ' : letI := (D (V).degree).topology;
          GenuineSmoothRep.{u, u, u}
            (leviPreimageCoefficientInclusion (V).shape (σ (V).degree)) ε.inverse),
        IsGenuineMetaplecticTensorProduct (V).shape n (σ (V).degree) hn (D (V).degree)
          ε.inverse (fun i => K ((V).shape.size i)) H c m hA (fun i => D ((V).shape.size i))
          (V).length_pos (V).factors ω τ →
        IsGenuineMetaplecticTensorProduct (V).shape n (σ (V).degree) hn (D (V).degree)
          ε.inverse (fun i => K ((V).shape.size i)) H c m hA (fun i => D ((V).shape.size i))
          (V).length_pos (V).factorsDown ω τ' →
        letI := (D (V).degree).topology
        ∃ L : GenuineSmoothRep.{u, u, u} (inl (σ (V).degree)) ε.inverse,
          IsIrreducibleHead
            ((kpNormalizedInduction (σ (V).degree) (D (V).degree) hn ε.inverse
              (V).shape).obj τ).obj.representation L.obj.representation ∧
          IsIrreducibleSocle
            ((kpNormalizedInduction (σ (V).degree) (D (V).degree) hn ε.inverse
              (V).shape).obj τ').obj.representation L.obj.representation) :
    ∀ ω : Subgroup.center (σ s₀).Extension →* ℂˣ,
      letI := (D s₀).topology
      letI := (D s₀).isTopologicalGroup
      ∀ L : KPGenuineSmoothRep.{u, u} (σ s₀) (D s₀).topology ε,
        IsKPSegmentHead hn hA K H c D ε Δ.val ω L →
        IsKPSegmentHead hn hA K H c D ε.inverse (V) ω⁻¹ L.contragredient := by
  intro ω L hL
  have hrev := Δ.reverseClause hn hA K H c D ε
  have hasc := (V).exists_ascendingTensor_of_descending hn hA K H c D ε.inverse
  have hadm := Δ.val.ascendingInduction_isAdmissible hn hA K H c D ε
  have hbase := Δ.base_isAdmissible
  have hG := kpCover_compactOpenCofinal (σ s₀) (D s₀)
  kp_expand_aux_proofs
  kp_normalize_at hasc hswap
  obtain ⟨m, τ, hτ, hL⟩ := hL
  have h1 := hrev ω m τ hτ
  obtain ⟨τv, hv, ⟨e⟩⟩ := h1
  have h2 := hasc m ω⁻¹ τv hv
  obtain ⟨τa, hτa⟩ := h2
  have hP := hadm m ω τ hbase hτ
  have h3 := hswap m ω⁻¹ τa τv hτa hv
  obtain ⟨Y, hYa, hYv⟩ := h3
  have hfin := GenuineSmoothRep.isIrreducibleHead_contragredient_of_swap hG hP e hL hYa hYv
  unfold IsKPSegmentHead
  kp_normalize_goal
  exact ⟨m, τa, hτa, hfin⟩

/-- The contragredient formulas of a cuspidal segment `Δ` follow from the swapped-constituent
property of the dual segment: for each metaplectic tensor of the ascending and of the descending
family of the dual segment, some irreducible representation is the irreducible socle of the
first normalized induction and the irreducible head of the second, and some irreducible
representation is the irreducible head of the first and the irreducible socle of the second. -/
theorem KPCuspidalSegment.contragredientFormulas_of_dualSwapped
    (hswapS : ∀ (m : NormalizedTwoCocycle.MapData
          (blockLeviCocycle (V).shape (fun i => K ((V).shape.size i)) H c)
          (σ (V).degree) (MonoidHom.id (rootsOfUnity n F)) ((V).shape.leviEmbedding F))
        (ω : Subgroup.center (σ (V).degree).Extension →* ℂˣ)
        (τ τ' : letI := (D (V).degree).topology;
          GenuineSmoothRep.{u, u, u}
            (leviPreimageCoefficientInclusion (V).shape (σ (V).degree)) ε.inverse),
        IsGenuineMetaplecticTensorProduct (V).shape n (σ (V).degree) hn (D (V).degree)
          ε.inverse (fun i => K ((V).shape.size i)) H c m hA (fun i => D ((V).shape.size i))
          (V).length_pos (V).factors ω τ →
        IsGenuineMetaplecticTensorProduct (V).shape n (σ (V).degree) hn (D (V).degree)
          ε.inverse (fun i => K ((V).shape.size i)) H c m hA (fun i => D ((V).shape.size i))
          (V).length_pos (V).factorsDown ω τ' →
        letI := (D (V).degree).topology
        ∃ Z : GenuineSmoothRep.{u, u, u} (inl (σ (V).degree)) ε.inverse,
          IsIrreducibleSocle
            ((kpNormalizedInduction (σ (V).degree) (D (V).degree) hn ε.inverse
              (V).shape).obj τ).obj.representation Z.obj.representation ∧
          IsIrreducibleHead
            ((kpNormalizedInduction (σ (V).degree) (D (V).degree) hn ε.inverse
              (V).shape).obj τ').obj.representation Z.obj.representation)
    (hswapH : ∀ (m : NormalizedTwoCocycle.MapData
          (blockLeviCocycle (V).shape (fun i => K ((V).shape.size i)) H c)
          (σ (V).degree) (MonoidHom.id (rootsOfUnity n F)) ((V).shape.leviEmbedding F))
        (ω : Subgroup.center (σ (V).degree).Extension →* ℂˣ)
        (τ τ' : letI := (D (V).degree).topology;
          GenuineSmoothRep.{u, u, u}
            (leviPreimageCoefficientInclusion (V).shape (σ (V).degree)) ε.inverse),
        IsGenuineMetaplecticTensorProduct (V).shape n (σ (V).degree) hn (D (V).degree)
          ε.inverse (fun i => K ((V).shape.size i)) H c m hA (fun i => D ((V).shape.size i))
          (V).length_pos (V).factors ω τ →
        IsGenuineMetaplecticTensorProduct (V).shape n (σ (V).degree) hn (D (V).degree)
          ε.inverse (fun i => K ((V).shape.size i)) H c m hA (fun i => D ((V).shape.size i))
          (V).length_pos (V).factorsDown ω τ' →
        letI := (D (V).degree).topology
        ∃ L : GenuineSmoothRep.{u, u, u} (inl (σ (V).degree)) ε.inverse,
          IsIrreducibleHead
            ((kpNormalizedInduction (σ (V).degree) (D (V).degree) hn ε.inverse
              (V).shape).obj τ).obj.representation L.obj.representation ∧
          IsIrreducibleSocle
            ((kpNormalizedInduction (σ (V).degree) (D (V).degree) hn ε.inverse
              (V).shape).obj τ').obj.representation L.obj.representation) :
    KPSegmentContragredientFormulas hn hA K H c D ε Δ := by
  have hrev := Δ.reverseClause hn hA K H c D ε
  have hsoc := Δ.socleClause hn hA K H c D ε hswapS
  have hhead := Δ.headClause hn hA K H c D ε hswapH
  unfold KPSegmentContragredientFormulas
  kp_expand_aux_proofs
  exact ⟨⟨Δ.contragredient, rfl⟩, fun ω => ⟨hrev ω, hsoc ω, hhead ω⟩⟩

end Clauses

/-- Kaplan, Lapid and Zou, Proposition 7.2, second part, from its first part: the socle and
cosocle assertions for every cuspidal segment imply the contragredient formulas. -/
theorem kpSegmentContragredientStatement_of_socleHead
    (hSH : KPSegmentSocleHeadStatement.{u}) : KPSegmentContragredientStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ
  dsimp only
  intro D ε Δ
  have hprop := Δ.contragredient.property
  obtain ⟨⟨hirr, hqc⟩, hred⟩ := hprop
  have hS := hSH F n hζ hn hA H hH c hc ψ hψ D ε.inverse Δ.val.contragredient hirr hqc hred
  refine KPCuspidalSegment.contragredientFormulas_of_dualSwapped hn hA _ H c D ε Δ ?_ ?_
  · intro m ω τ τ' hτ hτ'
    have h := hS m ω τ τ' hτ hτ'
    obtain ⟨⟨Z, hZs, -, hZh⟩, -⟩ := h
    kp_expand_aux_proofs
    exact ⟨Z, hZs, hZh⟩
  · intro m ω τ τ' hτ hτ'
    have h := hS m ω τ τ' hτ hτ'
    obtain ⟨-, ⟨L, hLh, -, hLs⟩⟩ := h
    kp_expand_aux_proofs
    exact ⟨L, hLh, hLs⟩

/-- Kaplan, Lapid and Zou, Proposition 7.2, contragredient formulas: for every cuspidal
segment `Δ` of a Kazhdan–Patterson cover and every central character `ω`, the dual segment is
cuspidal, `Π(Δ)_ω^∨ ≅ Π⃖(Δ^∨)_{ω⁻¹}`, `Z(Δ)_ω^∨ = Z(Δ^∨)_{ω⁻¹}` and
`L(Δ)_ω^∨ = L(Δ^∨)_{ω⁻¹}`. -/
theorem kpSegmentContragredientStatement : KPSegmentContragredientStatement.{u} :=
  kpSegmentContragredientStatement_of_socleHead kpSegmentSocleHead

end Langlands.KazhdanPatterson
