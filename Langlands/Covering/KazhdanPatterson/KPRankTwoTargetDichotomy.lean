import Langlands.Covering.KazhdanPatterson.KPRankTwoLinearIrreducibility
import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalTarget
import Langlands.Group.GL.RankOneDeterminant
import Langlands.Representation.Induction.BlockInducingRecovery
import Langlands.Representation.Classification.SegmentFullJacquetCentral
import Langlands.Representation.Classification.SupercuspidalContragredientAux
import Langlands.Representation.Classification.FiniteLengthProof
import Langlands.Representation.Parabolic.NaturalFirstAdjointness
import Langlands.Representation.Aubert.General.RationalLeviCuspidalJacquet
import Langlands.Representation.Unramified.SphericalConstituentExistenceProof

/-! # Principal series embeddings for ordinary representations in rank two -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear Classification Aubert.General

local notation "B₂" => BlockShape.singletons 2

/-- The ordinary representation embeds into a principal series with exceptional ratio. -/
def IsRankTwoExceptionalTarget {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear 2 F) W) : Prop :=
  ∃ χ : Fin 2 → Fˣ →* ℂˣ, (∀ i, IsOpen ((χ i).ker : Set Fˣ)) ∧
    ¬ IsRankTwoNonexceptional χ ∧ ∃ f : π.IntertwiningMap (rankTwoLinearPrincipal χ),
      Function.Injective f

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {W : Type} [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (GeneralLinear 2 F) W}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem proper_shape (B : BlockShape 2) (hp : B.parabolic F ≠ ⊤) : B = B₂ := by
  have hl : B.length = 2 := by
    have := B.length_le
    by_contra hn
    apply hp
    apply top_unique
    intro a _
    rw [B.mem_parabolic_iff]
    intro i j x y hij
    omega
  obtain ⟨k, s, hpos, hs⟩ := B
  change k = 2 at hl
  subst k
  rw [Fin.sum_univ_two] at hs
  have h0 := hpos 0
  have h1 := hpos 1
  have he : s = fun _ => 1 := by funext i; fin_cases i <;> simp <;> omega
  subst s
  rfl

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- The Borel Jacquet module detects ordinary nonsupercuspidality in rank two. -/
theorem rankTwo_nontrivial_jacquet (ha : IsAdmissible π) (hn : ¬ IsSupercuspidal π) :
    Nontrivial (Jacquet.Coinvariants π ((B₂).unipotentSubgroup F)) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro h
  apply hn
  refine (isSupercuspidal_iff_standard π).mpr ⟨ha, fun B hp => ?_⟩
  rw [proper_shape B hp]
  exact h

set_option maxHeartbeats 1000000 in
private theorem torus_map (τ : SmoothRep.{0,0,0} ℂ ((B₂).Levi F))
    (hi : τ.IsIrreducible) (ha : τ.IsAdmissible) :
    ∃ χ : Fin 2 → Fˣ →* ℂˣ, (∀ i, IsOpen ((χ i).ker : Set Fˣ)) ∧
      ∃ f : τ.representation.IntertwiningMap ((B₂).blockTensor (V := fun _ => ℂ) (rankTwoLines χ)),
        f ≠ 0 := by
  obtain ⟨ω, ho, hw⟩ := (B₂).exists_blockScalarCharacter ha hi
  let χ := fun i : Fin 2 => ω.comp (MonoidHom.mulSingle (fun _ : Fin 2 => Fˣ) i)
  have hχ (i : Fin 2) : IsOpen ((χ i).ker : Set Fˣ) :=
    ho.preimage (continuous_mulSingle (A := fun _ : Fin 2 => Fˣ) i)
  have hc (i : Fin 2) : HasScalarCharacter (rankTwoLines χ i) scalar (χ i) := by
    intro a v
    change (χ i (determinant (scalar a : GeneralLinear 1 F)) : ℂ) • v = _
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one]
  have : τ.representation.IsIrreducible := hi
  have : Nontrivial τ := CuspidalSupport.nontrivial_of_isIrreducible τ.representation
  obtain ⟨v, hv⟩ := exists_ne (0 : τ)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let e := (PiTensorProduct.constantBaseRingEquiv (Fin 2) ℂ).toLinearEquiv
  let f := e.symm.toLinearMap.comp l
  refine ⟨χ, hχ, ⟨f, ?_⟩, ?_⟩
  · intro g
    let a : Fin 2 → Fˣ := fun i => determinant (g i)
    have he : (B₂).blockScalarLevi F a = g := by
      funext i
      exact RankinSelberg.scalar_determinant_rankOne (g i)
    have hω : (ω a : ℂ) = ∏ i, (χ i (a i) : ℂ) := by
      conv_lhs => rw [← Finset.univ_prod_mulSingle a, map_prod, Fin.prod_univ_two]
      rw [Fin.prod_univ_two]
      rfl
    apply LinearMap.ext
    intro w
    simp only [LinearMap.comp_apply, ← he,
      SegmentFullJacquet.blockTensor_blockScalarLevi (B := B₂) (V := fun _ => ℂ) (σ := rankTwoLines χ) hc]
    rw [hw a w, map_smul, hω]
  · intro h
    have hh : e.symm (l v) = 0 := congrArg (fun q => q v) h
    exact one_ne_zero (hl.symm.trans (e.symm.map_eq_zero_iff.mp hh))

variable [CharZero F]

local notation "T₀" => CharZeroLocalField.topologicalData F

private theorem smooth_quotient {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hc : ∀ H : OpenSubgroup G, ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ K ≤ H)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (ha : IsAdmissible ρ) (hnt : Nontrivial V)
    (hfg : Module.Finite (MonoidAlgebra ℂ G) ρ.asModule) :
    ∃ τ : SmoothRep.{0,0,0} ℂ G, τ.IsIrreducible ∧ τ.IsAdmissible ∧
      ∃ q : ρ.IntertwiningMap τ.representation, Function.Surjective q := by
  let J := SmoothRep.of ρ ha.1
  have : Nontrivial J := hnt
  obtain ⟨τ, hτ, q, hq⟩ := CuspidalEmbedding.exists_irreducible_quotient_of_finite J hfg
  exact ⟨τ, hτ, Unramified.SphericalExistence.isAdmissible_of_surjective hc (SmoothRep.hom q) hq ha,
    SmoothRep.hom q, hq⟩

set_option maxHeartbeats 1200000 in
private theorem borel_quotient {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) (T : E.TopologicalData)
    (ρ : Representation ℂ (GeneralLinear 2 E.Carrier) W) (hi : ρ.IsIrreducible) :
    letI := T.topology
    IsAdmissible ρ → ¬ IsSupercuspidal ρ →
    ∃ τ : SmoothRep.{0,0,0} ℂ ((B₂).Levi E.Carrier), τ.IsIrreducible ∧ τ.IsAdmissible ∧
      ∃ q : (T.normalizedJacquet B₂ ρ).IntertwiningMap τ.representation, Function.Surjective q := by
  let := T.topology
  let := T.generalLinearTopologicalGroup 2
  intro ha hn
  have hfg : Module.Finite (MonoidAlgebra ℂ (GeneralLinear 2 E.Carrier)) ρ.asModule := inferInstance
  have hJ := Parabolic.normalizedJacquetFiniteGeneration p E T 2 B₂ W ρ ha.1 hfg
  have hj := FiniteLengthAssembly.isAdmissible_normalizedJacquet T B₂ ρ ha
  have hnz := rankTwo_nontrivial_jacquet (π := ρ) ha hn
  let := T.leviTopologicalGroup B₂
  refine smooth_quotient ?_ (T.normalizedJacquet B₂ ρ) hj ((B₂).jacquetModuleEquiv ρ).toEquiv.nontrivial hJ
  intro K
  obtain ⟨U, hU, hUK⟩ := T.leviCompactOpen B₂ K (K.isOpen.mem_nhds K.one_mem)
  exact ⟨U, hU, fun _ h => hUK h⟩

private theorem adjoint_embedding {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) (T : E.TopologicalData)
    (ρ : Representation ℂ (GeneralLinear 2 E.Carrier) W) (hi : ρ.IsIrreducible)
    {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    (τ : Representation ℂ ((B₂).Levi E.Carrier) V) (σ : Representation ℂ ((B₂).Levi E.Carrier) U)
    (q : (T.normalizedJacquet B₂ ρ).IntertwiningMap τ) (hq : Function.Surjective q)
    (f : τ.IntertwiningMap σ) (hf : f ≠ 0) :
    letI := T.topology
    IsSmooth ρ → ∃ j : ρ.IntertwiningMap (T.normalizedParabolicInduced B₂ σ), Function.Injective j := by
  let := T.topology
  let := T.generalLinearTopologicalGroup 2
  intro hs
  have hc : f.comp q ≠ 0 := by
    intro h
    apply hf
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := hq v
    exact congrArg (fun z => z w) h
  let e := Parabolic.FirstAdjointness.equiv T B₂ hs (σ := σ)
  exact ⟨e.symm (f.comp q),
    (Representation.IsIrreducible.injective_or_eq_zero _).resolve_right (e.symm.map_ne_zero_iff.mpr hc)⟩

set_option maxHeartbeats 1500000 in
/-- An irreducible admissible nonsupercuspidal representation embeds into the normalized
induction of two smooth characters. -/
theorem exists_rankTwo_linear_embedding (hi : π.IsIrreducible) (ha : IsAdmissible π)
    (hn : ¬ IsSupercuspidal π) :
    ∃ χ : Fin 2 → Fˣ →* ℂˣ, (∀ i, IsOpen ((χ i).ker : Set Fˣ)) ∧
      ∃ f : π.IntertwiningMap (rankTwoLinearPrincipal χ), Function.Injective f := by
  let E := CharZeroLocalField.padicField F
  let T := T₀
  obtain ⟨τ, hτ, had, q, hq⟩ := borel_quotient E T π hi ha hn
  have ht := torus_map (F := F)
  obtain ⟨χ, ho, f, hf⟩ := ht τ hτ had
  let : TopologicalSpace ((B₂).Levi E.Carrier) := T.leviTopology B₂
  exact ⟨χ, ho, adjoint_embedding E T π hi τ.representation
    ((B₂).blockTensor (V := fun _ => ℂ) (rankTwoLines χ)) q hq f hf ha.1⟩

/-- Away from the two exceptional ratios the embedding is an equivalence. -/
theorem rankTwo_target_dichotomy (hi : π.IsIrreducible) (ha : IsAdmissible π)
    (hn : ¬ IsSupercuspidal π) : IsRankTwoPrincipalTarget π ∨ IsRankTwoExceptionalTarget π := by
  obtain ⟨χ, ho, f, hf⟩ := exists_rankTwo_linear_embedding hi ha hn
  by_cases hg : IsRankTwoNonexceptional χ
  · have := rankTwoLinearPrincipal_irreducible χ ho hg
    refine Or.inl ⟨χ, ho, hg, ⟨f.ofBijective ?_⟩⟩
    apply (Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right
    intro he
    have : Nontrivial W := CuspidalSupport.nontrivial_of_isIrreducible π
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    exact hv (hf (by rw [he]; rfl))
  · exact Or.inr ⟨χ, ho, hg, f, hf⟩

end Langlands.KazhdanPatterson
