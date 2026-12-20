import Langlands.Endoscopy.TwistedGL.TemperedFromJacquetStatement
import Langlands.Endoscopy.TwistedGL.PinnedJacquetProof
import Langlands.Endoscopy.PinnedTwist
import Langlands.Representation.Classification.InverseTransposeAnalyticProof

/-! # The tempered normalization from the Jacquet comparison: the reduction -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining Whittaker MeasureTheory
open GenericIntertwining.BlockModels Classification

universe u v w z

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

section Blocks

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {n : ℕ}

/-- Blocks at equal indices are rank-isomorphic. -/
theorem blockRankIso_of_index_eq {B : BlockShape n} (π : Blocks.{u,v} F.canonicalTopologicalData B) {i j : Fin B.length}
    (h : i = j) : RankIso (π i) (π j) := by
  subst h
  exact RankIso.refl _

/-- Heterogeneously equal block data over equal shapes give rank-isomorphic blocks at
indices with equal values. -/
theorem blockRankIso_of_heq {B D : BlockShape n} (h : B = D) {ρ : Blocks.{u,v} F.canonicalTopologicalData B}
    {τ : Blocks.{u,v} F.canonicalTopologicalData D} (hρ : HEq ρ τ) (i : Fin B.length) (j : Fin D.length)
    (hij : i.val = j.val) : RankIso (ρ i) (τ j) := by
  subst h
  obtain rfl := eq_of_heq hρ
  obtain rfl : i = j := Fin.ext hij
  exact RankIso.refl _

/-- At exponent zero the twisted block acts as the original block. -/
theorem twistedBlocks_zero_apply {B : BlockShape n} (π : Blocks.{u,v} F.canonicalTopologicalData B)
    (i : Fin B.length) (g : GeneralLinear (B.size i) F.Carrier) (x : π i) :
    (twistedBlocks F.canonicalTopologicalData B π 0 i).representation g x =
      (π i).representation g x := by
  change ((F.canonicalTopologicalData.determinantComplexPower (B.size i) 0 g : ℂˣ) : ℂ) •
    (π i).representation g x = _
  rw [PadicField.TopologicalData.determinantComplexPower_zero]
  simp

/-- At exponent zero the Levi tensor action on a pure tensor is blockwise. -/
theorem leviTensor_zero_tprod {B : BlockShape n} (π : Blocks.{u,v} F.canonicalTopologicalData B)
    (m : B.Levi F.Carrier) (v : ∀ i, (π i : Type v)) :
    (leviTensor F.canonicalTopologicalData B π 0).representation m (PiTensorProduct.tprod ℂ v) =
      (PiTensorProduct.tprod ℂ (fun i => (π i).representation (m i) (v i)) :
        BlockTensor F.canonicalTopologicalData B π) := by
  refine (FiniteTensor.external_tprod
    (fun i => (twistedBlocks F.canonicalTopologicalData B π 0 i).representation) m v).trans ?_
  exact congrArg (PiTensorProduct.tprod ℂ) (funext fun i => twistedBlocks_zero_apply π i (m i) (v i))

end Blocks

section Theta

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : Continuous c) {n : ℕ}

/-- The Levi element whose block in position `j.rev` is the pinned twist of
block `j` of an element of the reversed Levi. -/
def reversedLeviTwist (D : BlockShape n) (u : D.reverse.Levi F.Carrier) : D.Levi F.Carrier :=
  Equiv.piCongrLeft (fun i => GeneralLinear (D.size i) F.Carrier) Fin.revPerm
    (fun j => glTwist c (D.reverse.size j) hc (u j))

/-- The block of `reversedLeviTwist` in position `j.rev`. -/
theorem reversedLeviTwist_rev (D : BlockShape n) (u : D.reverse.Levi F.Carrier) (j : Fin D.length) :
    reversedLeviTwist F c hc D u (Fin.revPerm j) = glTwist c (D.reverse.size j) hc (u j) :=
  Equiv.piCongrLeft_apply_apply _ _ _ _

/-- `reversedLeviTwist` maps the reversed Levi upper unipotent subgroup into the
original one. -/
theorem reversedLeviTwist_mem (D : BlockShape n) (u : leviUpperUnipotent (F := F.Carrier) D.reverse) :
    reversedLeviTwist F c hc D u.val ∈ leviUpperUnipotent (F := F.Carrier) D := by
  intro i _
  obtain ⟨j, rfl⟩ := Fin.revPerm.surjective i
  rw [reversedLeviTwist_rev]
  exact glTwist_mem_upper c hc ⟨u.val j, u.property j (Set.mem_univ j)⟩

/-- For a `c`-invariant character, `reversedLeviTwist` preserves the Levi Whittaker
character. -/
theorem leviWhittakerCharacter_reversedLeviTwist (ψ : AddChar F.Carrier ℂ) (hψ : ∀ x, ψ (c x) = ψ x)
    (D : BlockShape n) (u : leviUpperUnipotent (F := F.Carrier) D.reverse) :
    leviWhittakerCharacter D ψ ⟨reversedLeviTwist F c hc D u.val, reversedLeviTwist_mem F c hc D u⟩ =
      leviWhittakerCharacter D.reverse ψ u := by
  rw [leviWhittakerCharacter_apply, leviWhittakerCharacter_apply, ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h : leviUpperUnipotentCoordinate D (Fin.revPerm j)
      ⟨reversedLeviTwist F c hc D u.val, reversedLeviTwist_mem F c hc D u⟩ =
      upperTwist c hc _ (leviUpperUnipotentCoordinate D.reverse j u) :=
    Subtype.ext (reversedLeviTwist_rev F c hc D u.val j)
  rw [h]
  exact entrywiseCharacter_upperTwist c hc ψ hψ _

/-- The relabelling of tensors intertwines the reversed Levi action on the pulled-back
blocks with the original Levi action composed with `reversedLeviTwist`. -/
theorem leviTensor_thetaTensor (D : BlockShape n) (π : Blocks.{u,v} F.canonicalTopologicalData D)
    (u : D.reverse.Levi F.Carrier) (x : BlockTensor F.canonicalTopologicalData D π) :
    (leviTensor F.canonicalTopologicalData D.reverse (thetaBlocks F c hc hcont D π) 0).representation
        u (thetaTensor F c hc hcont D π x) =
      thetaTensor F c hc hcont D π
        ((leviTensor F.canonicalTopologicalData D π 0).representation (reversedLeviTwist F c hc D u) x) := by
  let δ := thetaBlocks F c hc hcont D π
  let Rδ : BlockTensor F.canonicalTopologicalData D.reverse δ →ₗ[ℂ]
      BlockTensor F.canonicalTopologicalData D.reverse δ :=
    (leviTensor F.canonicalTopologicalData D.reverse δ 0).representation u
  let Rπ : BlockTensor F.canonicalTopologicalData D π →ₗ[ℂ]
      BlockTensor F.canonicalTopologicalData D π :=
    (leviTensor F.canonicalTopologicalData D π 0).representation (reversedLeviTwist F c hc D u)
  let θT := thetaTensor F c hc hcont D π
  have h : Rδ ∘ₗ θT.toLinearMap = θT.toLinearMap ∘ₗ Rπ := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    show Rδ (θT (PiTensorProduct.tprod ℂ v)) = θT (Rπ (PiTensorProduct.tprod ℂ v))
    have eπ : Rπ (PiTensorProduct.tprod ℂ v) = PiTensorProduct.tprod ℂ
        (fun i => (π i).representation (reversedLeviTwist F c hc D u i) (v i)) :=
      leviTensor_zero_tprod π _ v
    have e1 : θT (PiTensorProduct.tprod ℂ v) =
        PiTensorProduct.tprod ℂ (s := fun j => (δ j : Type v)) (fun j => v (Fin.revPerm.symm j)) :=
      PiTensorProduct.reindex_tprod _ _
    have e2 : θT (PiTensorProduct.tprod ℂ
        (fun i => (π i).representation (reversedLeviTwist F c hc D u i) (v i))) =
        PiTensorProduct.tprod ℂ (fun j => (π (Fin.revPerm.symm j)).representation
          (reversedLeviTwist F c hc D u (Fin.revPerm.symm j)) (v (Fin.revPerm.symm j))) :=
      PiTensorProduct.reindex_tprod _ _
    have eδ : Rδ (PiTensorProduct.tprod ℂ (s := fun j => (δ j : Type v))
        (fun j => v (Fin.revPerm.symm j))) =
        PiTensorProduct.tprod ℂ
          (fun j => (δ j).representation (u j) (v (Fin.revPerm.symm j))) :=
      leviTensor_zero_tprod δ u _
    rw [eπ, e1, e2, eδ]
    refine congrArg (PiTensorProduct.tprod ℂ) (funext fun j => ?_)
    exact congrArg (fun g => (π (Fin.revPerm j)).representation g (v (Fin.revPerm j)))
      (reversedLeviTwist_rev F c hc D u j).symm
  exact LinearMap.congr_fun h x

/-- A Whittaker functional on the original Levi tensor, transported by the relabelling
`thetaTensor`, is a Whittaker functional for the pulled-back blocks on the reversed Levi. -/
theorem thetaFunctional_mem (ψ : UnitaryAdditiveCharacter F.Carrier) (hψ : ∀ x, ψ (c x) = ψ x)
    (D : BlockShape n) (π : Blocks.{u,v} F.canonicalTopologicalData D)
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData D π))
    (hω : ω ∈ functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ.complex)
      (leviTensor F.canonicalTopologicalData D π 0).representation) :
    ω.comp (thetaTensor F c hc hcont D π).symm.toLinearMap ∈
      functionals (leviUpperUnipotent D.reverse) (leviWhittakerCharacter D.reverse ψ.complex)
        (leviTensor F.canonicalTopologicalData D.reverse
          (thetaBlocks F c hc hcont D π) 0).representation := by
  have hψc : ∀ x, ψ.complex (c x) = ψ.complex x := fun x => by
    simp only [UnitaryAdditiveCharacter.complex_apply, hψ]
  intro u v
  obtain ⟨x, rfl⟩ := (thetaTensor F c hc hcont D π).surjective v
  have key := leviTensor_thetaTensor F c hc hcont D π u.val x
  have hw := hω ⟨_, reversedLeviTwist_mem F c hc D u⟩ x
  rw [leviWhittakerCharacter_reversedLeviTwist F c hc ψ.complex hψc D u] at hw
  calc ω ((thetaTensor F c hc hcont D π).symm
        ((leviTensor F.canonicalTopologicalData D.reverse
          (thetaBlocks F c hc hcont D π) 0).representation u (thetaTensor F c hc hcont D π x)))
      = ω ((leviTensor F.canonicalTopologicalData D π 0).representation
          (reversedLeviTwist F c hc D u.val) x) := by
        rw [key]
        exact congrArg ω (LinearEquiv.symm_apply_apply _ _)
    _ = (leviWhittakerCharacter D.reverse ψ.complex u : ℂ) * ω x := hw
    _ = (leviWhittakerCharacter D.reverse ψ.complex u : ℂ) *
          ω ((thetaTensor F c hc hcont D π).symm (thetaTensor F c hc hcont D π x)) := by
        rw [LinearEquiv.symm_apply_apply]

end Theta

section Transport

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {n : ℕ}

/-- The tensor product of block equivalences intertwines the Levi tensor actions at zero. -/
theorem blockEquivalences_leviTensor {D : BlockShape n}
    {π' π : Blocks.{u,v} F.canonicalTopologicalData D}
    (e : BlockEquivalences F.canonicalTopologicalData D π' π) (u : D.Levi F.Carrier)
    (x : BlockTensor F.canonicalTopologicalData D π') :
    PiTensorProduct.map (fun i => (e i).toLinearMap)
        ((leviTensor F.canonicalTopologicalData D π' 0).representation u x) =
      (leviTensor F.canonicalTopologicalData D π 0).representation u
        (PiTensorProduct.map (fun i => (e i).toLinearMap) x) := by
  let R' : BlockTensor F.canonicalTopologicalData D π' →ₗ[ℂ]
      BlockTensor F.canonicalTopologicalData D π' :=
    (leviTensor F.canonicalTopologicalData D π' 0).representation u
  let R : BlockTensor F.canonicalTopologicalData D π →ₗ[ℂ]
      BlockTensor F.canonicalTopologicalData D π :=
    (leviTensor F.canonicalTopologicalData D π 0).representation u
  let E : BlockTensor F.canonicalTopologicalData D π' →ₗ[ℂ]
      BlockTensor F.canonicalTopologicalData D π :=
    PiTensorProduct.map (fun i => (e i).toLinearMap)
  have h : E ∘ₗ R' = R ∘ₗ E := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    show E (R' (PiTensorProduct.tprod ℂ v)) = R (E (PiTensorProduct.tprod ℂ v))
    have e1 : R' (PiTensorProduct.tprod ℂ v) =
        PiTensorProduct.tprod ℂ (fun i => (π' i).representation (u i) (v i)) :=
      leviTensor_zero_tprod π' u v
    have e2 : E (PiTensorProduct.tprod ℂ v) =
        PiTensorProduct.tprod ℂ (fun i => (e i) (v i)) :=
      PiTensorProduct.map_tprod _ _
    have e3 : E (PiTensorProduct.tprod ℂ (fun i => (π' i).representation (u i) (v i))) =
        PiTensorProduct.tprod ℂ (fun i => (e i) ((π' i).representation (u i) (v i))) :=
      PiTensorProduct.map_tprod _ _
    have e4 : R (PiTensorProduct.tprod ℂ (fun i => (e i) (v i))) =
        PiTensorProduct.tprod ℂ (fun i => (π i).representation (u i) ((e i) (v i))) :=
      leviTensor_zero_tprod π u _
    rw [e1, e2, e3, e4]
    exact congrArg (PiTensorProduct.tprod ℂ) (funext fun i =>
      Representation.IntertwiningMap.isIntertwining (π' i).representation (π i).representation
        (e i).toIntertwiningMap (u i) (v i))
  exact LinearMap.congr_fun h x

/-- A Whittaker functional pulls back along the tensor product of block equivalences. -/
theorem functional_comp_blockEquivalences (ψ : AddChar F.Carrier ℂ) {D : BlockShape n}
    {π' π : Blocks.{u,v} F.canonicalTopologicalData D}
    (e : BlockEquivalences F.canonicalTopologicalData D π' π)
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData D π))
    (hω : ω ∈ functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ)
      (leviTensor F.canonicalTopologicalData D π 0).representation) :
    ω.comp (PiTensorProduct.map fun i => (e i).toLinearMap) ∈
      functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ)
        (leviTensor F.canonicalTopologicalData D π' 0).representation := by
  intro u x
  exact (congrArg ω (blockEquivalences_leviTensor e u.val x)).trans (hω u _)

/-- Whittaker functionals transport along an equality of block data. -/
theorem functional_comp_blockTensorCast (ψ : AddChar F.Carrier ℂ) {B D : BlockShape n}
    (h : B = D) {ρ : Blocks.{u,v} F.canonicalTopologicalData B}
    {τ : Blocks.{u,v} F.canonicalTopologicalData D} (hρ : HEq ρ τ)
    (ℓ : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData D τ))
    (hℓ : ℓ ∈ functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ)
      (leviTensor F.canonicalTopologicalData D τ 0).representation) :
    ℓ.comp (blockTensorCast F.canonicalTopologicalData h hρ).toLinearMap ∈
      functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ)
        (leviTensor F.canonicalTopologicalData B ρ 0).representation := by
  subst h
  obtain rfl := eq_of_heq hρ
  intro u x
  exact hℓ u x

/-- Jacquet families transport along an equality of block data, together with the
values on transported sections. -/
theorem jacquetFamily_cast [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    [MeasurableSpace (GeneralLinear n F.Carrier)] [BorelSpace (GeneralLinear n F.Carrier)]
    {E D : BlockShape n} (h : E = D) {ρ : Blocks.{u,v} F.canonicalTopologicalData E}
    {τ : Blocks.{u,v} F.canonicalTopologicalData D} (hρ : HEq ρ τ)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData E ρ))
    (Ω : ∀ s, functionals (upperUnipotent n F.Carrier) (entrywiseCharacter ψ.complex n)
      ((standard F E).ind (leviAction F E ρ s)))
    (hΩ : JacquetFamily F E ρ ψ μ ω Ω) :
    ∃ Ω₂ : ∀ t, functionals (upperUnipotent n F.Carrier) (entrywiseCharacter ψ.complex n)
        ((standard F D).ind (leviAction F D τ t)),
      JacquetFamily F D τ ψ μ (ω.comp (blockTensorCast F.canonicalTopologicalData h hρ).symm.toLinearMap)
        Ω₂ ∧
      ∀ (s : Fin E.length → ℂ) (t : Fin D.length → ℂ) (hst : HEq s t)
        (f : induced F.canonicalTopologicalData E ρ s),
        (Ω₂ t).val (source F D τ t (inducedCast F.canonicalTopologicalData h hρ hst f)) =
          (Ω s).val (source F E ρ s f) := by
  subst h
  obtain rfl := eq_of_heq hρ
  refine ⟨Ω, hΩ, fun s t hst f => ?_⟩
  obtain rfl := eq_of_heq hst
  rfl

end Transport

section Pullback

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : Continuous c) {n : ℕ}

/-- The pinned pullbacks of irreducible tempered blocks are irreducible and tempered. -/
theorem thetaBlocks_irreducible_tempered (D : BlockShape n)
    (π : Blocks.{u,v} F.canonicalTopologicalData D)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (i : Fin D.reverse.length) :
    (thetaBlocks F c hc hcont D π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (thetaBlocks F c hc hcont D π i).representation :=
  ⟨(isIrreducible_comp_continuousMulEquiv_iff _
      (glTwistContinuous c (D.size i.rev) hc hcont)).mpr (hπ i.rev).1,
    F.canonicalTopologicalData.isTempered_comp_continuousMulEquiv _
      (glTwistContinuous c (D.size i.rev) hc hcont) (hπ i.rev).2⟩

/-- Pulling back twice along the involutive pinned twist returns an isomorphic
representation, through the identity map. -/
theorem rankIso_pullback_pullback {m : ℕ}
    (A : SmoothRep.{0, u, v} ℂ (GeneralLinear m F.Carrier)) :
    RankIso A (SmoothRep.pullback (glTwistContinuous c m hc hcont)
      (SmoothRep.pullback (glTwistContinuous c m hc hcont) A)) := by
  refine RankIso.of_iso (SmoothRep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℂ A) ?_))
  intro g
  apply LinearMap.ext
  intro x
  show A.representation g x = A.representation (glTwist c m hc (glTwist c m hc g)) x
  rw [glTwist_glTwist]

end Pullback

section Main

set_option maxHeartbeats 4000000 in
/-- The tempered twisted equation at zero follows from the Jacquet existence theorem,
the normalized intertwining equation at zero and the pinned transport of Jacquet
functionals. -/
theorem temperedFromJacquet_of_pinnedJacquet
    (hP : PinnedJacquetStatement.{u, max u v, z}) : TemperedFromJacquetStatement.{u,v,z} := by
  intro hJ hTW p _ F K _ _ c hc hcont ψ ν n hn hψ
  dsimp only [HasTemperedComparison, WhittakerAtZero]
  intro D π' π w e hπ hLN W hW
  let : MeasurableSpace F.Carrier := borel _
  have : BorelSpace F.Carrier := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
  have : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
  obtain ⟨h, hδ, ω, hω0, hωfix⟩ := hLN
  obtain ⟨P, R, ⟨h', hπ', hs, R₀, hR₀, rfl⟩, hWR⟩ := hW
  have hψc : ∀ x, ψ.complex (c x) = ψ.complex x := fun x => by
    simp only [UnitaryAdditiveCharacter.complex_apply, hψ]
  -- Step 1: the pulled-back blocks are irreducible and tempered.
  have hδblk : ∀ i, (thetaBlocks F c hc hcont D π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (thetaBlocks F c hc hcont D π i).representation :=
    thetaBlocks_irreducible_tempered F c hc hcont D π (fun i => ⟨(hπ i).1, (hπ i).2.2⟩)
  -- Step 2: the transported functional on the reversed Levi.
  let ωθ : Module.Dual ℂ
      (BlockTensor F.canonicalTopologicalData D.reverse (thetaBlocks F c hc hcont D π)) :=
    ω.val.comp (thetaTensor F c hc hcont D π).symm.toLinearMap
  have hωθ : ωθ ∈ functionals (leviUpperUnipotent D.reverse)
      (leviWhittakerCharacter D.reverse ψ.complex)
      (leviTensor F.canonicalTopologicalData D.reverse
        (thetaBlocks F c hc hcont D π) 0).representation :=
    thetaFunctional_mem F c hc hcont ψ hψ D π ω.val ω.property
  have hωθ0 : ωθ ≠ 0 := by
    intro h0
    apply hω0
    apply Subtype.ext
    refine LinearMap.ext fun (x : BlockTensor F.canonicalTopologicalData D π) => ?_
    have hx : ω.val ((thetaTensor F c hc hcont D π).symm (thetaTensor F c hc hcont D π x)) = 0 :=
      LinearMap.congr_fun h0 (thetaTensor F c hc hcont D π x)
    rw [LinearEquiv.symm_apply_apply] at hx
    exact hx
  -- Step 3: the functional on the permuted blocks, and its description through the
  -- inducing normalization.
  let ω' : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData (permutedShape D.reverse w)
      (permutedBlocks (B := D.reverse) w (thetaBlocks F c hc hcont D π))) :=
    ωθ.comp (tensorReindex (B := D.reverse) (thetaBlocks F c hc hcont D π) w).symm.toLinearMap
  have hω'eq : ∀ y, ω' y = ω.val (PiTensorProduct.map (fun i => (e i).toLinearMap)
      (blockTensorCast F.canonicalTopologicalData h hδ y)) := by
    intro y
    have hfix := hωfix ((thetaTensor F c hc hcont D π).symm
      ((tensorReindex (B := D.reverse) (thetaBlocks F c hc hcont D π) w).symm y))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hfix
    exact hfix.symm
  have hω'fun : ω' = (ω.val.comp (PiTensorProduct.map fun i => (e i).toLinearMap)).comp
      (blockTensorCast F.canonicalTopologicalData h hδ).toLinearMap := LinearMap.ext hω'eq
  have hω' : ω' ∈ functionals (leviUpperUnipotent (permutedShape D.reverse w))
      (leviWhittakerCharacter (permutedShape D.reverse w) ψ.complex)
      (leviTensor F.canonicalTopologicalData (permutedShape D.reverse w)
        (permutedBlocks (B := D.reverse) w (thetaBlocks F c hc hcont D π)) 0).representation := by
    rw [hω'fun]
    exact functional_comp_blockTensorCast ψ.complex h hδ _
      (functional_comp_blockEquivalences ψ.complex e ω.val ω.property)
  have hω'0 : ω' ≠ 0 := by
    intro h0
    apply hωθ0
    apply LinearMap.ext
    intro x
    have hx : ωθ ((tensorReindex (B := D.reverse) (thetaBlocks F c hc hcont D π) w).symm
        (tensorReindex (B := D.reverse) (thetaBlocks F c hc hcont D π) w x)) = 0 :=
      LinearMap.congr_fun h0 (tensorReindex (B := D.reverse) (thetaBlocks F c hc hcont D π) w x)
    rw [LinearEquiv.symm_apply_apply] at hx
    exact hx
  -- Step 4: the Jacquet families on the reversed and on the permuted blocks.
  obtain ⟨Ωθ, hΩθ⟩ := hJ F D.reverse (thetaBlocks F c hc hcont D π) ψ ν.val.measure ωθ
    hδblk hωθ0 hωθ
  obtain ⟨ΩE, hΩE⟩ := hJ F (permutedShape D.reverse w)
    (permutedBlocks (B := D.reverse) w (thetaBlocks F c hc hcont D π)) ψ ν.val.measure ω'
    (fun i => hδblk _) hω'0 hω'
  -- Step 5: the rank isomorphisms required by the twisted block equation.
  have hrank : ∀ i, RankIso (thetaBlocks F c hc hcont D π i)
      (SmoothRep.pullback (glTwistContinuous c (D.reverse.size (w i).rev) hc hcont)
        (thetaBlocks F c hc hcont D π (w i).rev)) := by
    intro i
    refine (blockRankIso_of_index_eq (thetaBlocks F c hc hcont D π)
      (w.symm_apply_apply i).symm).trans ?_
    refine (blockRankIso_of_heq h hδ (w i) (w i) rfl).trans ?_
    refine (RankIso.of_iso (SmoothRep.mkIso (e (w i)))).trans ?_
    refine (blockRankIso_of_index_eq π (Fin.rev_rev (w i)).symm).trans ?_
    exact rankIso_pullback_pullback F c hc hcont _
  -- Step 6: the twisted block equation, at a parameter equal to zero.
  have key := hTW F c hc hcont D.reverse ψ ν (thetaBlocks F c hc hcont D π) w hδblk hrank
    ⟨ωθ, hωθ⟩ hωθ0 Ωθ ΩE hΩθ hΩE
  have hθ0 : thetaParameter (0 : Fin D.length → ℂ) = 0 := by
    funext i
    simp [thetaParameter]
  have key' : ∀ s : Fin D.reverse.length → ℂ, s = 0 →
      ∀ (R : InducedMap F.canonicalTopologicalData D.reverse (thetaBlocks F c hc hcont D π) s
        (permutedBlocks (B := D.reverse) w (thetaBlocks F c hc hcont D π))
        (permutedParameter (B := D.reverse) w s)),
      IsNormalizedValue F ψ ν (B := D.reverse) w (thetaBlocks F c hc hcont D π) s R →
      ∀ f, (ΩE (permutedParameter (B := D.reverse) w s)).val
          (source F (permutedShape D.reverse w)
            (permutedBlocks (B := D.reverse) w (thetaBlocks F c hc hcont D π))
            (permutedParameter (B := D.reverse) w s) (R f)) =
        (Ωθ s).val (source F D.reverse (thetaBlocks F c hc hcont D π) s f) := by
    rintro s rfl
    exact key
  -- Step 7: transport of the permuted Jacquet family, and pinned transport.
  obtain ⟨Ω₂, hΩ₂, hΩ₂eq⟩ := jacquetFamily_cast h hδ ψ ν.val.measure ω' ΩE hΩE
  have hcond : ∀ x, ωθ (thetaTensor F c hc hcont D π
      (PiTensorProduct.map (fun i => (e i).toLinearMap) x)) =
      (ω'.comp (blockTensorCast F.canonicalTopologicalData h hδ).symm.toLinearMap) x := by
    intro x
    have e1 : ωθ (thetaTensor F c hc hcont D π
        (PiTensorProduct.map (fun i => (e i).toLinearMap) x)) =
        ω.val (PiTensorProduct.map (fun i => (e i).toLinearMap) x) :=
      congrArg ω.val (LinearEquiv.symm_apply_apply _ _)
    have e2 : (ω'.comp (blockTensorCast F.canonicalTopologicalData h hδ).symm.toLinearMap) x =
        ω.val (PiTensorProduct.map (fun i => (e i).toLinearMap) x) := by
      have h2 := hω'eq ((blockTensorCast F.canonicalTopologicalData h hδ).symm x)
      rw [LinearEquiv.apply_symm_apply] at h2
      exact h2
    exact e1.trans e2.symm
  have hPJ := hP F c hc hcont D ψ ν.val.measure π' π e hψ
    (ω'.comp (blockTensorCast F.canonicalTopologicalData h hδ).symm.toLinearMap) ωθ hcond
    Ω₂ Ωθ hΩ₂ hΩθ 0 P
  -- Step 8: the Whittaker functional on the induction at zero.
  let L := (Ωθ (thetaParameter 0)).val ∘ₗ
    (source F D.reverse (thetaBlocks F c hc hcont D π) (thetaParameter 0)).toLinearMap ∘ₗ
      P.equiv.toLinearEquiv.toLinearMap
  have hL : L ∈ functionals (upperUnipotent n F.Carrier) (entrywiseCharacter ψ.complex n)
      (induced F.canonicalTopologicalData D π 0).representation := by
    intro u x
    have h1 : P.equiv.toLinearEquiv
        ((induced F.canonicalTopologicalData D π 0).representation
          (glTwist c n hc (glTwist c n hc u.val)) x) =
        (induced F.canonicalTopologicalData D.reverse (thetaBlocks F c hc hcont D π)
          (thetaParameter 0)).representation (glTwist c n hc u.val)
            (P.equiv.toLinearEquiv x) :=
      Representation.IntertwiningMap.isIntertwining _ _ P.equiv.toIntertwiningMap
        (glTwist c n hc u.val) x
    rw [glTwist_glTwist] at h1
    have h2 := Representation.IntertwiningMap.isIntertwining _ _
      (source F D.reverse (thetaBlocks F c hc hcont D π) (thetaParameter 0)).toIntertwiningMap
      (glTwist c n hc u.val) (P.equiv.toLinearEquiv x)
    have h3 := (Ωθ (thetaParameter 0)).property (upperTwist c hc n u)
      ((source F D.reverse (thetaBlocks F c hc hcont D π) (thetaParameter 0))
        (P.equiv.toLinearEquiv x))
    rw [entrywiseCharacter_upperTwist c hc ψ.complex hψc u] at h3
    calc L ((induced F.canonicalTopologicalData D π 0).representation u.val x)
        = (Ωθ (thetaParameter 0)).val
            ((source F D.reverse (thetaBlocks F c hc hcont D π) (thetaParameter 0))
              ((induced F.canonicalTopologicalData D.reverse (thetaBlocks F c hc hcont D π)
                (thetaParameter 0)).representation (glTwist c n hc u.val)
                  (P.equiv.toLinearEquiv x))) :=
          congrArg (fun y => (Ωθ (thetaParameter 0)).val
            ((source F D.reverse (thetaBlocks F c hc hcont D π) (thetaParameter 0)) y)) h1
      _ = _ := (congrArg (Ωθ (thetaParameter 0)).val h2).trans h3
  refine ⟨⟨L, hL⟩, ?_, ?_⟩
  · intro h0
    apply hΩθ.nonzero (thetaParameter 0)
    apply LinearMap.ext
    intro y
    have hy := LinearMap.congr_fun (congrArg Subtype.val h0)
      (P.equiv.toLinearEquiv.symm
        ((source F D.reverse (thetaBlocks F c hc hcont D π) (thetaParameter 0)).toLinearEquiv.symm
          y))
    have e1 := LinearEquiv.apply_symm_apply P.equiv.toLinearEquiv
      ((source F D.reverse (thetaBlocks F c hc hcont D π) (thetaParameter 0)).toLinearEquiv.symm y)
    have e2 := LinearEquiv.apply_symm_apply
      (source F D.reverse (thetaBlocks F c hc hcont D π) (thetaParameter 0)).toLinearEquiv y
    calc (Ωθ (thetaParameter 0)).val y
        = (Ωθ (thetaParameter 0)).val
            ((source F D.reverse (thetaBlocks F c hc hcont D π) (thetaParameter 0)).toLinearEquiv
              (P.equiv.toLinearEquiv (P.equiv.toLinearEquiv.symm
                ((source F D.reverse (thetaBlocks F c hc hcont D π)
                  (thetaParameter 0)).toLinearEquiv.symm y)))) := by
          rw [e1, e2]
      _ = 0 := hy
  · intro f
    rw [hWR f]
    have s1 := hPJ (((inducedCast F.canonicalTopologicalData h' hπ' hs).toIntertwiningMap.comp R₀)
      (P.equiv.toLinearEquiv f))
    have s2 := hΩ₂eq _ 0 hs (R₀ (P.equiv.toLinearEquiv f))
    have s3 := key' (thetaParameter 0) hθ0 R₀ hR₀ (P.equiv.toLinearEquiv f)
    exact s1.trans (s2.trans s3)

/-- The tempered twisted equation at zero follows from the Jacquet existence theorem and
the normalized intertwining equation at zero. -/
theorem temperedFromJacquet : TemperedFromJacquetStatement.{u,v,z} :=
  temperedFromJacquet_of_pinnedJacquet pinnedJacquet

end Main

end Langlands.Endoscopy.TwistedGL
