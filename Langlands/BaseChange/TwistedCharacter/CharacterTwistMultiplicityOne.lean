import Langlands.BaseChange.TwistedCharacter.CharacterTwistDevissage
import Langlands.Representation.Smooth.ConstituentSupport
import Langlands.Representation.Tensor.SmoothSubquotients
import Langlands.Representation.Exponents.WeylBranchPiecesSubquotient

/-!
# A constituent of multiplicity one under a character-twisted operator

Let `χ : G → ℂ` take nonzero values and let `T` be a bijective `χ`-twisted endomorphism
(`ρ(g) ∘ T = χ(g) · (T ∘ ρ(g))`) of a smooth representation `X` of finite length. Let `ρ₀` be an
irreducible constituent of `X` of composition multiplicity one that carries a nonzero `χ`-twisted
endomorphism. This module finds `T`-stable invariant subspaces `Z ⊂ Y` of `X` with `Y / Z ≅ ρ₀`
such that `ρ₀` is not a constituent of `Z` or of `X / Y`, and such that the operator induced by
`T` on `Y / Z` is nonzero. If moreover `X` is admissible and `G` is a locally compact,
Hausdorff, totally disconnected topological group with its Borel structure, then for every
left-invariant measure finite on compact sets the twisted trace `φ ↦ tr(X(φ) ∘ T)`, minus the
twisted trace of `Y / Z` with the induced operator, lies in every subspace of distributions
containing the twisted traces of the admissible irreducible subquotients of `X` not isomorphic
to `ρ₀`, for all their `χ`-twisted endomorphisms. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis CategoryTheory

universe uG z w u₁ u₂ u₃

section Occurrence

variable {G : Type uG} [Group G] {V : Type z} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {W : Type w} [AddCommGroup W] [Module ℂ W]

/-- The representation `σ` occurs between the invariant subspaces `P` and `S` of `ρ`: some
invariant subspace `U ≤ S` maps onto `σ` by an intertwiner vanishing on `U ∩ P`. Thus `σ` is a
quotient of a subrepresentation of `S / (S ∩ P)`. -/
def OccursBetween (σ : Representation ℂ G W) (P S : Subrepresentation ρ) : Prop :=
  ∃ (U : Subrepresentation ρ) (q : U.toRepresentation.IntertwiningMap σ),
    U ≤ S ∧ Function.Surjective q ∧ ∀ u : U.toSubmodule, (u : V) ∈ P.toSubmodule → q u = 0

variable {σ : Representation ℂ G W}

/-- Occurrence between `P` and `S` persists when `P` shrinks and `S` grows. -/
theorem OccursBetween.mono {P P' S S' : Subrepresentation ρ} (hP : P' ≤ P) (hS : S ≤ S')
    (h : OccursBetween σ P S) : OccursBetween σ P' S' := by
  obtain ⟨U, q, hU, hq, hk⟩ := h
  exact ⟨U, q, hU.trans hS, hq, fun u hu => hk u (hP hu)⟩

/-- The inclusion of nested invariant subspaces, as an intertwiner. -/
def subrepresentationInclusion {U U' : Subrepresentation ρ} (h : U' ≤ U) :
    U'.toRepresentation.IntertwiningMap U.toRepresentation :=
  (Submodule.inclusion (fun _ hx => h hx)).intertwiningMap_of_isIntertwiningMap _ _
    (fun _ _ => rfl)

/-- An occurrence of an irreducible `σ` between `P` and `S` lies either between `P` and `S ∩ M`
or between `M` and `S`: the intertwiner onto `σ` is either onto on `U ∩ M` or zero there. -/
theorem OccursBetween.split [σ.IsIrreducible] {P S : Subrepresentation ρ}
    (M : Subrepresentation ρ) (h : OccursBetween σ P S) :
    OccursBetween σ P (S ⊓ M) ∨ OccursBetween σ M S := by
  obtain ⟨U, q, hU, hq, hk⟩ := h
  let ι := subrepresentationInclusion (ρ := ρ) (inf_le_left : U ⊓ M ≤ U)
  rcases Representation.IsIrreducible.surjective_or_eq_zero (q.comp ι) with hs | h0
  · exact Or.inl ⟨U ⊓ M, q.comp ι, inf_le_inf_right M hU, hs, fun u hu => hk (ι u) hu⟩
  · refine Or.inr ⟨U, q, hU, hq, fun u hu => ?_⟩
    have h1 := congrArg (fun f => f ⟨u.1, u.2, hu⟩) h0
    exact h1

/-- Pulling an occurrence back along a surjective twisted endomorphism. If
`ρ(g) (f x) = ψ(g) · f (ρ(g) x)` and `B (σ(g) y) = ψ(g) · σ(g) (B y)` with `f` and `B` onto, an
occurrence of `σ` in `S` gives one in every `S'` containing the preimage of `S` under `f`. -/
theorem OccursBetween.of_twisted_surjective (ψ : G → ℂ) (hψ : ∀ g, ψ g ≠ 0)
    (f : V →ₗ[ℂ] V) (hfs : Function.Surjective f) (hf : ∀ g x, ρ g (f x) = ψ g • f (ρ g x))
    (B : W →ₗ[ℂ] W) (hBs : Function.Surjective B) (hB : ∀ g y, B (σ g y) = ψ g • σ g (B y))
    {S S' : Subrepresentation ρ} (hS : ∀ x, f x ∈ S.toSubmodule → x ∈ S'.toSubmodule)
    (h : OccursBetween σ ⊥ S) : OccursBetween σ ⊥ S' := by
  obtain ⟨U, q, hU, hq, -⟩ := h
  have hf' : ∀ g x, f (ρ g x) = (ψ g)⁻¹ • ρ g (f x) := fun g x => by
    rw [hf, smul_smul, inv_mul_cancel₀ (hψ g), one_smul]
  let U' : Subrepresentation ρ :=
    { toSubmodule := U.toSubmodule.comap f
      apply_mem_toSubmodule := fun g x hx => by
        change f (ρ g x) ∈ U.toSubmodule
        rw [hf']
        exact U.toSubmodule.smul_mem _ (U.apply_mem_toSubmodule g hx) }
  let r : U'.toSubmodule →ₗ[ℂ] U.toSubmodule := f.restrict (fun _ hx => hx)
  let q' : U'.toRepresentation.IntertwiningMap σ :=
    (B ∘ₗ q.toLinearMap ∘ₗ r).intertwiningMap_of_isIntertwiningMap _ _ (fun g x => by
      have hx : r (U'.toRepresentation g x) = (ψ g)⁻¹ • U.toRepresentation g (r x) :=
        Subtype.ext (hf' g x.1)
      change B (q (r (U'.toRepresentation g x))) = σ g (B (q (r x)))
      rw [hx, map_smul, q.isIntertwining, map_smul, hB, smul_smul, inv_mul_cancel₀ (hψ g),
        one_smul])
  refine ⟨U', q', fun x hx => hS x (hU hx), fun y => ?_, fun u hu => ?_⟩
  · obtain ⟨y', rfl⟩ := hBs y
    obtain ⟨u, rfl⟩ := hq y'
    obtain ⟨x, hx⟩ := hfs u.1
    have hxU : x ∈ U'.toSubmodule := show f x ∈ U.toSubmodule from hx ▸ u.2
    refine ⟨⟨x, hxU⟩, ?_⟩
    change B (q (r ⟨x, hxU⟩)) = B (q u)
    have hr : r ⟨x, hxU⟩ = u := Subtype.ext hx
    rw [hr]
  · have h0 : u = 0 := Subtype.ext ((Submodule.mem_bot ℂ).mp hu)
    rw [h0, map_zero]

/-- An occurrence between `0` and `S` makes `σ` a subquotient of the subrepresentation `S`. -/
theorem OccursBetween.isSubquotient_toRepresentation {S : Subrepresentation ρ}
    (h : OccursBetween σ ⊥ S) : WeylBranchPieces.IsSubquotient S.toRepresentation σ := by
  obtain ⟨U, q, hU, hq, -⟩ := h
  let U' : Subrepresentation S.toRepresentation :=
    { toSubmodule := U.toSubmodule.comap S.toSubmodule.subtype
      apply_mem_toSubmodule := fun g _ hx => U.apply_mem_toSubmodule g hx }
  let r : U'.toSubmodule →ₗ[ℂ] U.toSubmodule := S.toSubmodule.subtype.restrict (fun _ hx => hx)
  let q' : U'.toRepresentation.IntertwiningMap σ :=
    (q.toLinearMap ∘ₗ r).intertwiningMap_of_isIntertwiningMap _ _
      (fun g x => q.isIntertwining _ _ g (r x))
  refine ⟨U', q', fun y => ?_⟩
  obtain ⟨u, rfl⟩ := hq y
  exact ⟨⟨⟨u.1, hU u.2⟩, u.2⟩, rfl⟩

/-- A subquotient of `ρ` occurs between `0` and the whole space. -/
theorem occursBetween_bot_top_of_isSubquotient (h : WeylBranchPieces.IsSubquotient ρ σ) :
    OccursBetween σ (⊥ : Subrepresentation ρ) ⊤ := by
  obtain ⟨U, q, hq⟩ := h
  refine ⟨U, q, le_top, hq, fun u hu => ?_⟩
  have h0 : u = 0 := Subtype.ext ((Submodule.mem_bot ℂ).mp hu)
  rw [h0, map_zero]

end Occurrence

section Factor

variable {G : Type uG} [Group G]
  {X₁ : Type u₁} [AddCommGroup X₁] [Module ℂ X₁] {ρ₁ : Representation ℂ G X₁}
  {X₂ : Type u₂} [AddCommGroup X₂] [Module ℂ X₂] {ρ₂ : Representation ℂ G X₂}
  {X₃ : Type u₃} [AddCommGroup X₃] [Module ℂ X₃] {ρ₃ : Representation ℂ G X₃}

/-- An intertwiner vanishing on the kernel of a surjective intertwiner `φ` factors through
`φ`. -/
theorem exists_intertwiningMap_factor (φ : ρ₁.IntertwiningMap ρ₂) (hφ : Function.Surjective φ)
    (q : ρ₁.IntertwiningMap ρ₃) (h : ∀ x, φ x = 0 → q x = 0) :
    ∃ q' : ρ₂.IntertwiningMap ρ₃, ∀ x, q' (φ x) = q x := by
  have hker : LinearMap.ker φ.toLinearMap ≤ LinearMap.ker q.toLinearMap := fun x hx => h x hx
  let e := φ.toLinearMap.quotKerEquivOfSurjective hφ
  let l : X₂ →ₗ[ℂ] X₃ :=
    (LinearMap.ker φ.toLinearMap).liftQ q.toLinearMap hker ∘ₗ e.symm.toLinearMap
  have hl : ∀ x, l (φ x) = q x := by
    intro x
    have he : e.symm (φ x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change (LinearMap.ker φ.toLinearMap).liftQ q.toLinearMap hker (e.symm (φ x)) = q x
    rw [he]
    rfl
  refine ⟨l.intertwiningMap_of_isIntertwiningMap _ _ (fun g y => ?_), hl⟩
  obtain ⟨x, rfl⟩ := hφ y
  rw [← φ.isIntertwining, hl, hl, q.isIntertwining]

end Factor

section QuotientOccurrence

variable {G : Type uG} [Group G] {V : Type z} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {W : Type w} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ G W}

/-- An occurrence between `P` and the whole space makes `σ` a subquotient of the quotient
representation on `V / P`. -/
theorem OccursBetween.isSubquotient_quotient {P : Subrepresentation ρ}
    (h : OccursBetween σ P ⊤) : WeylBranchPieces.IsSubquotient P.quotient σ := by
  obtain ⟨U, q, -, hq, hk⟩ := h
  let Ubar : Subrepresentation P.quotient :=
    { toSubmodule := U.toSubmodule.map P.toSubmodule.mkQ
      apply_mem_toSubmodule := fun g x hx => by
        obtain ⟨u, hu, rfl⟩ := hx
        exact ⟨ρ g u, U.apply_mem_toSubmodule g hu, rfl⟩ }
  let φl : U.toSubmodule →ₗ[ℂ] Ubar.toSubmodule :=
    (P.toSubmodule.mkQ ∘ₗ U.toSubmodule.subtype).codRestrict Ubar.toSubmodule
      (fun u => Submodule.mem_map_of_mem u.2)
  let φ : U.toRepresentation.IntertwiningMap Ubar.toRepresentation :=
    φl.intertwiningMap_of_isIntertwiningMap _ _ (fun _ _ => rfl)
  have hφ : Function.Surjective φ := by
    rintro ⟨x, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  obtain ⟨qbar, hqbar⟩ := exists_intertwiningMap_factor φ hφ q (fun u hu => hk u (by
    have h1 : Submodule.Quotient.mk (p := P.toSubmodule) (u : V) = 0 := congrArg Subtype.val hu
    exact (Submodule.Quotient.mk_eq_zero P.toSubmodule).mp h1))
  refine ⟨Ubar, qbar, fun y => ?_⟩
  obtain ⟨u, rfl⟩ := hq y
  exact ⟨φ u, hqbar u⟩

end QuotientOccurrence

section Twisted

variable {G : Type uG} [Group G] {V : Type z} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}

/-- A nonzero `χ`-twisted endomorphism of an irreducible representation is bijective: its
kernel and image are invariant. -/
theorem bijective_of_character_twisted [ρ.IsIrreducible] (χ : G → ℂ) (hχ : ∀ g, χ g ≠ 0)
    (A : Module.End ℂ V) (hA0 : A ≠ 0) (hA : ∀ g, ρ g ∘ₗ A = χ g • (A ∘ₗ ρ g)) :
    Function.Bijective A := by
  constructor
  · rcases eq_bot_or_eq_top (characterTwistedPreimage χ hχ A hA ⊥) with h | h
    · apply LinearMap.ker_eq_bot.mp
      have h' := congrArg Subrepresentation.toSubmodule h
      rw [← Submodule.comap_bot]
      exact h'
    · exfalso
      apply hA0
      ext x
      have hx : x ∈ (characterTwistedPreimage χ hχ A hA ⊥).toSubmodule := by
        rw [h]
        exact Submodule.mem_top
      exact (Submodule.mem_bot ℂ).mp hx
  · rcases eq_bot_or_eq_top (characterTwistedImage χ A hA ⊤) with h | h
    · exfalso
      apply hA0
      ext x
      have hx : A x ∈ (characterTwistedImage χ A hA ⊤).toSubmodule :=
        Submodule.mem_map_of_mem Submodule.mem_top
      rw [h] at hx
      exact (Submodule.mem_bot ℂ).mp hx
    · intro y
      have hy : y ∈ (characterTwistedImage χ A hA ⊤).toSubmodule := by
        rw [h]
        exact Submodule.mem_top
      obtain ⟨x, -, hx⟩ := hy
      exact ⟨x, hx⟩

/-- The inverse of a bijective `ψ`-twisted endomorphism is `ψ⁻¹`-twisted. -/
theorem character_twisted_symm (ψ : G → ℂ) (hψ : ∀ g, ψ g ≠ 0) (e : V ≃ₗ[ℂ] V)
    (he : ∀ g x, ρ g (e x) = ψ g • e (ρ g x)) (g : G) (x : V) :
    ρ g (e.symm x) = (ψ g)⁻¹ • e.symm (ρ g x) := by
  apply e.injective
  rw [map_smul, LinearEquiv.apply_symm_apply]
  have h := he g (e.symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, smul_smul, inv_mul_cancel₀ (hψ g), one_smul]

end Twisted

section MultiplicityOne

open SmoothRep SmoothRep.IrreducibleGrothendieckProof

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- A smooth subrepresentation of a finite-length representation has finite length. -/
theorem smoothSubrepresentation_hasFiniteLength {A : SmoothRep.{0, uG, z} ℂ G}
    (hA : A.HasFiniteLength) (S : Subrepresentation A.representation) :
    (A.subrepresentation S).HasFiniteLength :=
  hA.of_injective (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _
    (SmoothRep.hom (A.subtype S))) (A.subtype_injective S)

/-- A smooth quotient of a finite-length representation has finite length. -/
theorem smoothQuotient_hasFiniteLength {A : SmoothRep.{0, uG, z} ℂ G}
    (hA : A.HasFiniteLength) (S : Subrepresentation A.representation) :
    (A.quotient S).HasFiniteLength :=
  hA.of_surjective (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _
    (SmoothRep.hom (A.mkQ S))) (A.mkQ_surjective S)

/-- Composition multiplicities add over a subrepresentation and its quotient. -/
theorem compositionMultiplicity_eq_subrepresentation_add_quotient
    (A : SmoothRep.{0, uG, z} ℂ G) (hA : A.HasFiniteLength)
    (S : Subrepresentation A.representation) (τ : SmoothRep.{0, uG, z} ℂ G)
    (hτ : τ.IsIrreducible) :
    compositionMultiplicity ⟨A, hA⟩ τ =
      compositionMultiplicity
          ⟨A.subrepresentation S, smoothSubrepresentation_hasFiniteLength hA S⟩ τ +
        compositionMultiplicity ⟨A.quotient S, smoothQuotient_hasFiniteLength hA S⟩ τ := by
  have h := compositionFactors_shortExact
    ⟨A.subrepresentation S, smoothSubrepresentation_hasFiniteLength hA S⟩ ⟨A, hA⟩
    ⟨A.quotient S, smoothQuotient_hasFiniteLength hA S⟩
    (SmoothRep.hom (A.subtype S)) (SmoothRep.hom (A.mkQ S))
    ⟨A.subtype_injective S, A.mkQ_surjective S, by
      change LinearMap.range S.toSubmodule.subtype = LinearMap.ker S.toSubmodule.mkQ
      rw [Submodule.range_subtype, Submodule.ker_mkQ]⟩
  have h' := congrArg (fun c => c (irreducibleIsoClass τ hτ)) h
  simp only [Finsupp.add_apply, compositionFactors_apply] at h'
  exact_mod_cast h'

/-- Let `T` be a bijective `χ`-twisted endomorphism of a finite-length smooth representation
`X`, and let `ρ₀` be irreducible with a nonzero `χ`-twisted endomorphism and composition
multiplicity one in `X`. There are a `T`-stable invariant subspace `Y` and an intertwiner `q` of
`Y` onto `ρ₀` with `T`-stable kernel `Z`, such that `ρ₀` is not a constituent of `X / Y` or of
`Z`, and the operator induced by `T` on `Y / Z` is nonzero. -/
theorem exists_characterTwistStable_constituent
    (X : SmoothRep.{0, uG, z} ℂ G) (hX : X.HasFiniteLength) (χ : G → ℂ) (hχ : ∀ g, χ g ≠ 0)
    (T : Module.End ℂ X) (hTb : Function.Bijective T)
    (hT : ∀ g, X.representation g ∘ₗ T = χ g • (T ∘ₗ X.representation g))
    (ρ₀ : SmoothRep.{0, uG, z} ℂ G) (hρ₀ : ρ₀.IsIrreducible) (A₀ : Module.End ℂ ρ₀)
    (hA₀ : A₀ ≠ 0)
    (hA₀χ : ∀ g, ρ₀.representation g ∘ₗ A₀ = χ g • (A₀ ∘ₗ ρ₀.representation g))
    (hm : compositionMultiplicity ⟨X, hX⟩ ρ₀ = 1) :
    ∃ (Y : Subrepresentation X.representation) (hY : ∀ v ∈ Y.toSubmodule, T v ∈ Y.toSubmodule)
      (q : (X.subrepresentation Y).representation.IntertwiningMap ρ₀.representation)
      (hZ : ∀ v ∈ q.ker.toSubmodule,
        subrepresentationRestrictEnd Y T hY v ∈ q.ker.toSubmodule),
      Function.Surjective q ∧
      compositionMultiplicity ⟨X.quotient Y, smoothQuotient_hasFiniteLength hX Y⟩ ρ₀ = 0 ∧
      compositionMultiplicity ⟨(X.subrepresentation Y).subrepresentation q.ker,
        smoothSubrepresentation_hasFiniteLength
          (smoothSubrepresentation_hasFiniteLength hX Y) q.ker⟩ ρ₀ = 0 ∧
      quotientDescendEnd q.ker (subrepresentationRestrictEnd Y T hY) hZ ≠ 0 := by
  classical
  have : ρ₀.representation.IsIrreducible := hρ₀
  have hnt : Nontrivial ρ₀ :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ₀.representation.asModule
  have hpos : ∀ (A : SmoothRep.{0, uG, z} ℂ G) (hA : A.HasFiniteLength),
      WeylBranchPieces.IsSubquotient A.representation ρ₀.representation →
      0 < compositionMultiplicity ⟨A, hA⟩ ρ₀ := fun A hA h =>
    (compositionMultiplicity_pos_iff_isSubquotient ⟨A, hA⟩ ρ₀ hρ₀).mpr
      (isSubquotient_iff_representation.mpr h)
  -- An occurrence in a subspace and in the corresponding quotient would give multiplicity two.
  have hMO : ∀ M : Subrepresentation X.representation,
      OccursBetween ρ₀.representation ⊥ M → OccursBetween ρ₀.representation M ⊤ → False := by
    intro M h₁ h₂
    have a := hpos (X.subrepresentation M) (smoothSubrepresentation_hasFiniteLength hX M)
      h₁.isSubquotient_toRepresentation
    have b := hpos (X.quotient M) (smoothQuotient_hasFiniteLength hX M)
      h₂.isSubquotient_quotient
    have c := compositionMultiplicity_eq_subrepresentation_add_quotient X hX M ρ₀ hρ₀
    omega
  have hinf : ∀ M₁ M₂ : Subrepresentation X.representation,
      OccursBetween ρ₀.representation ⊥ M₁ → OccursBetween ρ₀.representation ⊥ M₂ →
        OccursBetween ρ₀.representation ⊥ (M₁ ⊓ M₂) := fun M₁ M₂ h₁ h₂ =>
    (h₁.split M₂).resolve_right fun h => hMO M₂ h₂ (h.mono le_rfl le_top)
  have htop : OccursBetween ρ₀.representation (⊥ : Subrepresentation X.representation) ⊤ :=
    occursBetween_bot_top_of_isSubquotient (isSubquotient_iff_representation.mp
      ((compositionMultiplicity_pos_iff_isSubquotient ⟨X, hX⟩ ρ₀ hρ₀).mp (by omega)))
  -- A minimal invariant subspace in which `ρ₀` occurs; it is the least one.
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp hX).2
  have : WellFoundedLT (Subrepresentation X.representation) :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso
      (ρ := X.representation)).strictMono.wellFoundedLT
  obtain ⟨Y₀, hY₀, hY₀min⟩ := (wellFounded_lt (α := Subrepresentation X.representation)).has_min
    {M | OccursBetween ρ₀.representation ⊥ M} ⟨⊤, htop⟩
  have hY₀least : ∀ M, OccursBetween ρ₀.representation ⊥ M → Y₀ ≤ M := by
    intro M hM
    by_contra hle
    exact hY₀min _ (hinf Y₀ M hY₀ hM)
      (lt_of_le_of_ne inf_le_left (fun heq => hle (inf_eq_left.mp heq)))
  obtain ⟨Y, q, hYY₀, hq, -⟩ := hY₀
  have hYocc : OccursBetween ρ₀.representation ⊥ Y := ⟨Y, q, le_rfl, hq, fun u hu => by
    have h0 : u = 0 := Subtype.ext ((Submodule.mem_bot ℂ).mp hu)
    rw [h0, map_zero]⟩
  have hYleast : ∀ M, OccursBetween ρ₀.representation ⊥ M → Y ≤ M :=
    fun M hM => hYY₀.trans (hY₀least M hM)
  -- The twisted operators and their inverses.
  let Te : X ≃ₗ[ℂ] X := LinearEquiv.ofBijective T hTb
  let Ae : ρ₀ ≃ₗ[ℂ] ρ₀ :=
    LinearEquiv.ofBijective A₀ (bijective_of_character_twisted χ hχ A₀ hA₀ hA₀χ)
  have hTp : ∀ g x, X.representation g (T x) = χ g • T (X.representation g x) :=
    fun g x => LinearMap.congr_fun (hT g) x
  have hAp : ∀ g y, ρ₀.representation g (A₀ y) = χ g • A₀ (ρ₀.representation g y) :=
    fun g y => LinearMap.congr_fun (hA₀χ g) y
  have hTinv : ∀ g x, X.representation g (Te.symm x) = (χ g)⁻¹ • Te.symm (X.representation g x) :=
    character_twisted_symm χ hχ Te hTp
  have hAinv : ∀ g y, Ae.symm (ρ₀.representation g y) = χ g • ρ₀.representation g (Ae.symm y) := by
    intro g y
    have h := character_twisted_symm χ hχ Ae hAp g y
    rw [h, smul_smul, mul_inv_cancel₀ (hχ g), one_smul]
  have hAfwd : ∀ g y, A₀ (ρ₀.representation g y) = (χ g)⁻¹ • ρ₀.representation g (A₀ y) := by
    intro g y
    rw [hAp, smul_smul, inv_mul_cancel₀ (hχ g), one_smul]
  -- `T` maps `Y` onto itself.
  have hY : ∀ v ∈ Y.toSubmodule, T v ∈ Y.toSubmodule := by
    have h := hYocc.of_twisted_surjective χ hχ T hTb.2 hTp Ae.symm.toLinearMap Ae.symm.surjective
      hAinv (S' := characterTwistedPreimage χ hχ T hT Y) (fun _ hx => hx)
    exact fun v hv => hYleast _ h hv
  have hYsurj : ∀ v ∈ Y.toSubmodule, ∃ w ∈ Y.toSubmodule, T w = v := by
    have h := hYocc.of_twisted_surjective (fun g => (χ g)⁻¹) (fun g => inv_ne_zero (hχ g))
      Te.symm.toLinearMap Te.symm.surjective hTinv Ae.toLinearMap Ae.surjective hAfwd
      (S' := characterTwistedImage χ T hT Y) (fun x hx => ⟨Te.symm x, hx, Te.apply_symm_apply x⟩)
    intro v hv
    obtain ⟨w, hw, hwv⟩ := hYleast _ h hv
    exact ⟨w, hw, hwv⟩
  let TY : Module.End ℂ (X.subrepresentation Y) := subrepresentationRestrictEnd Y T hY
  have hTYsurj : Function.Surjective TY := by
    rintro ⟨v, hv⟩
    obtain ⟨w, hw, hwv⟩ := hYsurj v hv
    exact ⟨⟨w, hw⟩, Subtype.ext hwv⟩
  have hTYp : ∀ g y, TY ((X.subrepresentation Y).representation g y) =
      (χ g)⁻¹ • (X.subrepresentation Y).representation g (TY y) := by
    intro g y
    have h := LinearMap.congr_fun (subrepresentationRestrictEnd_twisted (hS := hY) χ hT g) y
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
    change TY ((X.subrepresentation Y).representation g y) =
      (χ g)⁻¹ • (X.subrepresentation Y).representation g (TY y)
    rw [h, smul_smul, inv_mul_cancel₀ (hχ g), one_smul]
  let q' : (X.subrepresentation Y).representation.IntertwiningMap ρ₀.representation := q
  -- Multiplicities of `ρ₀` in `X / Y`, `Z = ker q` and `Y / Z`.
  have hYfin := smoothSubrepresentation_hasFiniteLength hX Y
  have hmY : 0 < compositionMultiplicity ⟨X.subrepresentation Y, hYfin⟩ ρ₀ :=
    hpos (X.subrepresentation Y) hYfin hYocc.isSubquotient_toRepresentation
  have hXY := compositionMultiplicity_eq_subrepresentation_add_quotient X hX Y ρ₀ hρ₀
  let e₀ : ((X.subrepresentation Y).quotient q'.ker).representation.Equiv ρ₀.representation :=
    Representation.Equiv.mk (q'.toLinearMap.quotKerEquivOfSurjective hq) (fun g => by
      apply Submodule.linearMap_qext
      ext v
      exact q'.isIntertwining _ _ g v)
  have hmD : 0 < compositionMultiplicity
      ⟨(X.subrepresentation Y).quotient q'.ker, smoothQuotient_hasFiniteLength hYfin q'.ker⟩ ρ₀ :=
    hpos _ _ (WeylBranchPieces.IsSubquotient.of_equiv e₀)
  have hYZ := compositionMultiplicity_eq_subrepresentation_add_quotient (X.subrepresentation Y)
    hYfin q'.ker ρ₀ hρ₀
  have hmZ : compositionMultiplicity ⟨(X.subrepresentation Y).subrepresentation q'.ker,
      smoothSubrepresentation_hasFiniteLength hYfin q'.ker⟩ ρ₀ = 0 := by
    omega
  -- Every intertwiner from `Y` to `ρ₀` vanishes on `Z`.
  have hcanon : ∀ q₂ : (X.subrepresentation Y).representation.IntertwiningMap ρ₀.representation,
      ∀ v ∈ q'.ker.toSubmodule, q₂ v = 0 := by
    intro q₂ v hv
    by_contra hne
    let ι := WeylBranchPieces.subtypeMap q'.ker
    rcases Representation.IsIrreducible.surjective_or_eq_zero (q₂.comp ι) with hs | h0
    · have := hpos ((X.subrepresentation Y).subrepresentation q'.ker)
        (smoothSubrepresentation_hasFiniteLength hYfin q'.ker)
        (WeylBranchPieces.IsSubquotient.of_surjective _ hs)
      omega
    · exact hne (congrArg (fun f => f ⟨v, hv⟩) h0)
  let q₂ : (X.subrepresentation Y).representation.IntertwiningMap ρ₀.representation :=
    (Ae.symm.toLinearMap ∘ₗ q'.toLinearMap ∘ₗ TY).intertwiningMap_of_isIntertwiningMap _ _
      (fun g y => by
        change Ae.symm (q' (TY ((X.subrepresentation Y).representation g y))) =
          ρ₀.representation g (Ae.symm (q' (TY y)))
        rw [hTYp, map_smul, q'.isIntertwining, map_smul, hAinv, smul_smul,
          inv_mul_cancel₀ (hχ g), one_smul])
  have hZ : ∀ v ∈ q'.ker.toSubmodule, TY v ∈ q'.ker.toSubmodule := by
    intro v hv
    have h : Ae.symm (q' (TY v)) = 0 := hcanon q₂ v hv
    exact (LinearEquiv.map_eq_zero_iff Ae.symm).mp h
  have hTbar : quotientDescendEnd q'.ker TY hZ ≠ 0 := by
    intro h0
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : ρ₀)
    obtain ⟨w, rfl⟩ := hq y₀
    obtain ⟨w', rfl⟩ := hTYsurj w
    have h1 := LinearMap.congr_fun h0 (Submodule.Quotient.mk w')
    change Submodule.Quotient.mk (p := q'.ker.toSubmodule) (TY w') = 0 at h1
    exact hy₀ ((Submodule.Quotient.mk_eq_zero _).mp h1)
  exact ⟨Y, hY, q', hZ, hq, by omega, hmZ, hTbar⟩

end MultiplicityOne

section Subquotients

open SmoothRep SmoothRep.IrreducibleGrothendieckProof Classification

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- A smooth subrepresentation is a subquotient. -/
theorem subrepresentation_isSubquotient (A : SmoothRep.{0, uG, z} ℂ G)
    (S : Subrepresentation A.representation) : IsSubquotient (A.subrepresentation S) A :=
  isSubquotient_iff_exists.mpr ⟨_, A.subtype S, 𝟙 _, A.subtype_injective S, fun x => ⟨x, rfl⟩⟩

/-- A smooth quotient is a subquotient. -/
theorem quotient_isSubquotient (A : SmoothRep.{0, uG, z} ℂ G)
    (S : Subrepresentation A.representation) : IsSubquotient (A.quotient S) A :=
  isSubquotient_iff_exists.mpr ⟨A, 𝟙 A, A.mkQ S, fun _ _ h => h, A.mkQ_surjective S⟩

/-- Subquotients of subquotients are subquotients. -/
theorem smoothIsSubquotient_trans {A B C : SmoothRep.{0, uG, z} ℂ G}
    (h₁ : IsSubquotient A B) (h₂ : IsSubquotient B C) : IsSubquotient A C :=
  isSubquotient_iff_representation.mpr
    ((isSubquotient_iff_representation.mp h₂).trans (isSubquotient_iff_representation.mp h₁))

end Subquotients

section Trace

open SmoothRep SmoothRep.IrreducibleGrothendieckProof Classification

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Let `T` be a bijective `χ`-twisted endomorphism of an admissible finite-length smooth
representation `X`, and let `ρ₀` be irreducible with a nonzero `χ`-twisted endomorphism and
composition multiplicity one in `X`. There are an admissible `D ≅ ρ₀` with a nonzero `χ`-twisted
endomorphism `A` such that, for every left Haar measure, `tr(X(φ) ∘ T) - tr(D(φ) ∘ A)` lies in
every subspace of distributions containing the twisted traces of all `χ`-twisted endomorphisms of
the admissible irreducible subquotients of `X` not isomorphic to `ρ₀`. -/
theorem twistedDistribution_sub_mem_of_multiplicityOne
    (X : SmoothRep.{0, uG, z} ℂ G) (hXadm : X.IsAdmissible) (hX : X.HasFiniteLength)
    (χ : G → ℂ) (hχ : ∀ g, χ g ≠ 0) (T : Module.End ℂ X) (hTb : Function.Bijective T)
    (hT : ∀ g, X.representation g ∘ₗ T = χ g • (T ∘ₗ X.representation g))
    (ρ₀ : SmoothRep.{0, uG, z} ℂ G) (hρ₀ : ρ₀.IsIrreducible) (A₀ : Module.End ℂ ρ₀)
    (hA₀ : A₀ ≠ 0)
    (hA₀χ : ∀ g, ρ₀.representation g ∘ₗ A₀ = χ g • (A₀ ∘ₗ ρ₀.representation g))
    (hm : compositionMultiplicity ⟨X, hX⟩ ρ₀ = 1) :
    ∃ (D : SmoothRep.{0, uG, z} ℂ G) (hD : D.IsAdmissible) (A : Module.End ℂ D),
      Nonempty (D ≅ ρ₀) ∧ A ≠ 0 ∧
      (∀ g, D.representation g ∘ₗ A = χ g • (A ∘ₗ D.representation g)) ∧
      ∀ (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
        (L : Submodule ℂ (Distribution G)),
        (∀ (D' : SmoothRep.{0, uG, z} ℂ G) (hD' : D'.IsAdmissible), D'.IsIrreducible →
          IsSubquotient D' X → IsEmpty (D' ≅ ρ₀) →
          ∀ A' : Module.End ℂ D',
            (∀ g, D'.representation g ∘ₗ A' = χ g • (A' ∘ₗ D'.representation g)) →
            twistedDistribution μ D'.representation hD' A' ∈ L) →
        twistedDistribution μ X.representation hXadm T -
          twistedDistribution μ D.representation hD A ∈ L := by
  classical
  obtain ⟨Y, hY, q, hZ, hq, hmXY, hmZ, hTbar⟩ :=
    exists_characterTwistStable_constituent X hX χ hχ T hTb hT ρ₀ hρ₀ A₀ hA₀ hA₀χ hm
  have hcofinal (U : OpenSubgroup G) :
      ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ K ≤ U := by
    obtain ⟨K, hKU, hK, _⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ U
    exact ⟨K, hK, hKU⟩
  let Yo := X.subrepresentation Y
  have hYfin := smoothSubrepresentation_hasFiniteLength hX Y
  have hseq₁ : LinearMap.range (SmoothRep.hom (X.subtype Y)).toLinearMap =
      LinearMap.ker (SmoothRep.hom (X.mkQ Y)).toLinearMap := by
    change LinearMap.range Y.toSubmodule.subtype = LinearMap.ker Y.toSubmodule.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  obtain ⟨hYadm, hQadm⟩ := (isAdmissible_iff_of_shortExact hcofinal (SmoothRep.hom (X.subtype Y))
    (SmoothRep.hom (X.mkQ Y)) (X.subtype_injective Y) (X.mkQ_surjective Y) hseq₁
    X.isSmooth).mp hXadm
  have hseq₂ : LinearMap.range (SmoothRep.hom (Yo.subtype q.ker)).toLinearMap =
      LinearMap.ker (SmoothRep.hom (Yo.mkQ q.ker)).toLinearMap := by
    change LinearMap.range q.ker.toSubmodule.subtype = LinearMap.ker q.ker.toSubmodule.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  obtain ⟨hZadm, hDadm⟩ := (isAdmissible_iff_of_shortExact hcofinal
    (SmoothRep.hom (Yo.subtype q.ker)) (SmoothRep.hom (Yo.mkQ q.ker))
    (Yo.subtype_injective q.ker) (Yo.mkQ_surjective q.ker) hseq₂ Yo.isSmooth).mp hYadm
  let TY : Module.End ℂ Yo := subrepresentationRestrictEnd Y T hY
  have hTY := subrepresentationRestrictEnd_twisted (hS := hY) χ hT
  let e₀ : (Yo.quotient q.ker).representation.Equiv ρ₀.representation :=
    Representation.Equiv.mk (q.toLinearMap.quotKerEquivOfSurjective hq) (fun g => by
      apply Submodule.linearMap_qext
      ext v
      exact q.isIntertwining _ _ g v)
  refine ⟨Yo.quotient q.ker, hDadm, quotientDescendEnd q.ker TY hZ, ⟨mkIso e₀⟩, hTbar,
    quotientDescendEnd_twisted (hS := hZ) χ hTY, ?_⟩
  intro μ _ _ L hspan
  have h₁ := twistedDistribution_shortExact μ hYadm hXadm hQadm (SmoothRep.hom (X.subtype Y))
    (SmoothRep.hom (X.mkQ Y)) (X.subtype_injective Y) (X.mkQ_surjective Y) hseq₁ TY T
    (quotientDescendEnd Y T hY) (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
  have h₂ := twistedDistribution_shortExact μ hZadm hYadm hDadm
    (SmoothRep.hom (Yo.subtype q.ker)) (SmoothRep.hom (Yo.mkQ q.ker))
    (Yo.subtype_injective q.ker) (Yo.mkQ_surjective q.ker) hseq₂
    (subrepresentationRestrictEnd q.ker TY hZ) TY (quotientDescendEnd q.ker TY hZ)
    (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
  -- The two outer pieces have no constituent isomorphic to `ρ₀`.
  have hfree : ∀ (P : SmoothRep.{0, uG, z} ℂ G) (hP : P.HasFiniteLength),
      compositionMultiplicity ⟨P, hP⟩ ρ₀ = 0 → IsSubquotient P X →
      ∀ (D' : SmoothRep.{0, uG, z} ℂ G) (hD' : D'.IsAdmissible), D'.IsIrreducible →
        IsSubquotient D' P →
        ∀ A' : Module.End ℂ D',
          (∀ g, D'.representation g ∘ₗ A' = χ g • (A' ∘ₗ D'.representation g)) →
          twistedDistribution μ D'.representation hD' A' ∈ L := by
    intro P hP hmP hPX D' hD' hirr hD'P A' hA'
    refine hspan D' hD' hirr (smoothIsSubquotient_trans hD'P hPX) ⟨fun e => ?_⟩ A' hA'
    have hpos := (compositionMultiplicity_pos_iff_isSubquotient ⟨P, hP⟩ ρ₀ hρ₀).mpr
      (IsSubquotient.of_iso_left e hD'P)
    omega
  have hZmem := twistedDistribution_mem_of_finiteLength_character μ χ hχ L
    (Yo.subrepresentation q.ker) hZadm (smoothSubrepresentation_hasFiniteLength hYfin q.ker)
    (subrepresentationRestrictEnd q.ker TY hZ)
    (subrepresentationRestrictEnd_twisted (hS := hZ) χ hTY)
    (hfree _ (smoothSubrepresentation_hasFiniteLength hYfin q.ker) hmZ
      (smoothIsSubquotient_trans (subrepresentation_isSubquotient Yo q.ker)
        (subrepresentation_isSubquotient X Y)))
  have hQmem := twistedDistribution_mem_of_finiteLength_character μ χ hχ L
    (X.quotient Y) hQadm (smoothQuotient_hasFiniteLength hX Y) (quotientDescendEnd Y T hY)
    (quotientDescendEnd_twisted (hS := hY) χ hT)
    (hfree _ (smoothQuotient_hasFiniteLength hX Y) hmXY (quotient_isSubquotient X Y))
  rw [h₁, h₂]
  convert L.add_mem hZmem hQmem using 1
  abel

end Trace

end Langlands.BaseChange
