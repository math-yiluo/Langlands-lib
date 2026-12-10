import Langlands.Representation.Classification.CommonImageMultiplicityOneProof

/-!
# Irreducible images from a positive detection threshold

Let `F` be a functor from smooth representations to algebraic representations
that preserves surjections and injections and is exact on the canonical short
exact sequences of subrepresentations, and let `τ` be a test representation.
If `τ` occurs `m > 0` times in `F A`, and every count of `τ` in `F P` is at least
`m` for every nonzero quotient `P` of `A` and for every nonzero subrepresentation
`P` of `B`, then the image of every nonzero intertwiner `A → B` is irreducible.
-/

noncomputable section

namespace Langlands.Classification

open CategoryTheory

universe uG uH uV uW uT

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {H : Type uH} [Monoid H]

/-- The threshold criterion. Let `F` be exact on the canonical short exact
sequences of subrepresentations, with `m > 0` copies of `τ` in `F A`. If every
count of `τ` in `F P` is at least `m` for every nonzero quotient `P` of `A` and for
every nonzero subrepresentation `P` of `B`, then the actual image of a nonzero
intertwiner `f : A → B` is irreducible. -/
theorem isIrreducible_image_of_threshold
    (F : SmoothRep.{0, uG, uV} ℂ G ⥤ Rep.{uW} ℂ H)
    [F.PreservesEpimorphisms] [F.PreservesMonomorphisms]
    (hexact : ∀ (I : SmoothRep.{0, uG, uV} ℂ G) (S : Subrepresentation I.representation),
      LinearMap.range (F.map (SmoothRep.subtype I S)).hom.toLinearMap =
        LinearMap.ker (F.map (SmoothRep.mkQ I S)).hom.toLinearMap)
    (A B : SmoothRep.{0, uG, uV} ℂ G) (τ : Rep.{uT} ℂ H) (m : ℕ) (hm : 0 < m)
    (hA : HasJordanHolderMultiplicity (F.obj A) τ m)
    (hqlow : ∀ (P : SmoothRep.{0, uG, uV} ℂ G) (q : A ⟶ P),
      Function.Surjective (SmoothRep.hom q) → q ≠ 0 →
        ∀ c : ℕ, HasJordanHolderMultiplicity (F.obj P) τ c → m ≤ c)
    (hjlow : ∀ (P : SmoothRep.{0, uG, uV} ℂ G) (j : P ⟶ B),
      Function.Injective (SmoothRep.hom j) → j ≠ 0 →
        ∀ c : ℕ, HasJordanHolderMultiplicity (F.obj P) τ c → m ≤ c)
    (f : A ⟶ B) (hf : f ≠ 0) :
    (SmoothRep.image f).IsIrreducible := by
  let I := SmoothRep.image f
  let q : A ⟶ I := SmoothRep.ofHom
    { toLinearMap := (SmoothRep.hom f).toLinearMap.rangeRestrict
      isIntertwining' g := by
        ext x
        apply Subtype.ext
        exact congrArg (fun l : A →ₗ[ℂ] B => l x) ((SmoothRep.hom f).isIntertwining' g) }
  let j : I ⟶ B := SmoothRep.imageι f
  have hq : Function.Surjective (SmoothRep.hom q) := by
    rintro ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  have hj : Function.Injective (SmoothRep.hom j) :=
    SmoothRep.subtype_injective B (SmoothRep.hom f).range
  have hfac : f = q ≫ j := by
    have h : SmoothRep.hom f = SmoothRep.hom (q ≫ j) := by
      ext x
      rfl
    exact congrArg (fun k : A.representation.IntertwiningMap B.representation =>
      SmoothRep.ofHom k) h
  have hqne : q ≠ 0 := by
    intro h
    exact hf (by simpa [h] using hfac)
  -- a count of `τ` in `F I`, bounded by `m`
  let : Epi q := (SmoothRep.epi_iff_surjective q).mpr hq
  have hFq : Function.Surjective (F.map q).hom :=
    (Rep.epi_iff_surjective (F.map q)).mp inferInstance
  let K₀ : Rep.{uW} ℂ H := Rep.of (F.map q).hom.ker.toRepresentation
  let i₀ : K₀.ρ.IntertwiningMap (F.obj A).ρ :=
    { toLinearMap := (F.map q).hom.ker.toSubmodule.subtype
      isIntertwining' _ := rfl }
  obtain ⟨mK, mI, -, hFI, hmI⟩ :=
    jordanHolderShortExactDecomposition ℂ H K₀ (F.obj A) (F.obj I) τ i₀ (F.map q).hom
      (Submodule.injective_subtype _) hFq (Submodule.range_subtype _) m hA
  have hle : mI ≤ m := by omega
  have hbot_top : (⊥ : Subrepresentation I.representation) ≠ ⊤ := by
    intro h
    apply hqne
    have hzero : SmoothRep.hom q = 0 := by
      ext x
      have hx : SmoothRep.hom q x ∈ (⊥ : Subrepresentation I.representation) := by
        rw [h]
        trivial
      exact hx
    exact congrArg (fun k : A.representation.IntertwiningMap I.representation =>
      SmoothRep.ofHom k) hzero
  let : Nontrivial (Subrepresentation I.representation) := ⟨⟨⊥, ⊤, hbot_top⟩⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro S hSbot
  by_contra hStop
  let P := SmoothRep.subrepresentation I S
  let Q := SmoothRep.quotient I S
  let a : P ⟶ I := SmoothRep.subtype I S
  let b : I ⟶ Q := SmoothRep.mkQ I S
  have ha : Function.Injective (SmoothRep.hom a) := SmoothRep.subtype_injective I S
  have hb : Function.Surjective (SmoothRep.hom b) := SmoothRep.mkQ_surjective I S
  have haneq : a ≫ j ≠ 0 := by
    intro hz
    apply hSbot
    apply Subrepresentation.toSubmodule_injective
    apply le_antisymm ?_ bot_le
    intro x hx
    have hxzero := congrArg (fun k : P ⟶ B => SmoothRep.hom k ⟨x, hx⟩) hz
    exact (map_eq_zero_iff (SmoothRep.hom j) hj).mp hxzero
  have hbneq : q ≫ b ≠ 0 := by
    intro hz
    apply hStop
    apply Subrepresentation.toSubmodule_injective
    apply top_unique
    intro x _
    obtain ⟨y, hy⟩ := hq x
    have hxzero := congrArg (fun k : A ⟶ Q => SmoothRep.hom k y) hz
    change (SmoothRep.hom b) (SmoothRep.hom q y) = 0 at hxzero
    rw [hy] at hxzero
    rw [← Submodule.ker_mkQ S.toSubmodule]
    exact hxzero
  let : Mono a := (SmoothRep.mono_iff_injective a).mpr ha
  let : Epi b := (SmoothRep.epi_iff_surjective b).mpr hb
  have hFa : Function.Injective (F.map a).hom :=
    (Rep.mono_iff_injective (F.map a)).mp inferInstance
  have hFb : Function.Surjective (F.map b).hom :=
    (Rep.epi_iff_surjective (F.map b)).mp inferInstance
  obtain ⟨mP, mQ, hFP, hFQ, hsum⟩ :=
    jordanHolderShortExactDecomposition ℂ H (F.obj P) (F.obj I) (F.obj Q) τ
      (F.map a).hom (F.map b).hom hFa hFb (hexact I S) mI hFI
  have hmP := hjlow P (a ≫ j) (hj.comp ha) haneq mP hFP
  have hmQ := hqlow Q (q ≫ b) (hb.comp hq) hbneq mQ hFQ
  omega

end Langlands.Classification
