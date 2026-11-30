import Langlands.Representation.Unitary.FixedVectorOperatorAlgebra
import Langlands.Analysis.OperatorAlgebraFiniteOrbit
import Langlands.Representation.Jacquet.FixedVectorSplittingProof

/-!
# Occurrence of an irreducible admissible representation in a unitary representation

Let `π₁` be a strongly continuous unitary representation of a topological group `Γ` on a
nonzero complex Hilbert space `E`, and let `C` be a star-closed set of operators commuting with
`π₁` such that `π₁` and `C` together leave invariant no closed subspace other than `⊥` and `⊤`.
If the identity of `Γ` has a neighbourhood basis of compact open subgroups, if the irreducible
smooth representations of `Γ` are admissible and if, for every compact open subgroup `K`, the
dimensions of their `K`-fixed vectors are uniformly bounded, then some irreducible admissible
representation of `Γ` has a nonzero equivariant linear map into `E`
(`exists_admissible_occurrence`).
-/

noncomputable section

open scoped InnerProductSpace

namespace Langlands.UnitaryOccurrence

universe uG uE uW

variable {Γ : Type uG} [Group Γ]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

section Quotient

variable {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- **Irreducibility of a quotient.** If `X` is a proper subrepresentation and every
subrepresentation containing `X` and some vector outside `X` is everything, then the quotient
by `X` is irreducible. -/
theorem isIrreducible_quotient {σ : Representation ℂ Γ W} (X : Subrepresentation σ)
    (hX : X.toSubmodule ≠ ⊤)
    (hmax : ∀ Z : Subrepresentation σ, X ≤ Z → (∃ z ∈ Z, z ∉ X) → Z = ⊤) :
    X.quotient.IsIrreducible := by
  have hne : (⊥ : Subrepresentation X.quotient) ≠ ⊤ := by
    intro h
    obtain ⟨w, hw⟩ : ∃ w, w ∉ X.toSubmodule := by
      by_contra hcon
      push Not at hcon
      exact hX (eq_top_iff.mpr fun w _ => hcon w)
    have hmem : (Submodule.Quotient.mk w : W ⧸ X.toSubmodule) ∈
        (⊤ : Subrepresentation X.quotient) := Submodule.mem_top (R := ℂ)
    rw [← h] at hmem
    exact hw ((Submodule.Quotient.mk_eq_zero _).mp ((Submodule.mem_bot ℂ).mp hmem))
  refine { exists_pair_ne := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := fun Y => ?_ }
  by_cases hY : Y = ⊥
  · exact Or.inl hY
  right
  let Z : Subrepresentation σ :=
    { toSubmodule := Y.toSubmodule.comap X.toSubmodule.mkQ
      apply_mem_toSubmodule := fun g v hv => Y.apply_mem_toSubmodule g hv }
  have hXZ : X ≤ Z := fun v hv => by
    change Submodule.Quotient.mk v ∈ Y.toSubmodule
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hv]
    exact Y.toSubmodule.zero_mem
  obtain ⟨q, hqY, hq0⟩ : ∃ q ∈ Y, q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hY
    apply Subrepresentation.toSubmodule_injective
    change Y.toSubmodule = ⊥
    rw [eq_bot_iff]
    intro q hq
    exact (Submodule.mem_bot ℂ).mpr (hcon q hq)
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hZ := hmax Z hXZ
    ⟨z, hqY, fun hz => hq0 ((Submodule.Quotient.mk_eq_zero _).mpr hz)⟩
  apply Subrepresentation.toSubmodule_injective
  change Y.toSubmodule = ⊤
  rw [eq_top_iff]
  intro q' _
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
  have hw : w ∈ Z := by
    rw [hZ]
    exact Submodule.mem_top (R := ℂ)
  exact hw

variable [TopologicalSpace Γ]

/-- A subrepresentation consisting of smooth vectors is smooth. -/
theorem isSmooth_toRepresentation_of_le {σ : Representation ℂ Γ W} (Z : Subrepresentation σ)
    (hZ : Z.toSubmodule ≤ smoothVectors σ) : IsSmooth Z.toRepresentation := by
  intro v
  obtain ⟨K, hK⟩ := hZ v.2
  exact ⟨K, fun k => Subtype.ext (hK k)⟩

/-- Quotients of smooth representations are smooth. -/
theorem isSmooth_quotient {σ : Representation ℂ Γ W} (hσ : IsSmooth σ)
    (X : Subrepresentation σ) : IsSmooth X.quotient := by
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨K, hK⟩ := hσ x
  refine ⟨K, fun k => ?_⟩
  change Submodule.Quotient.mk (σ (k : Γ) x) = Submodule.Quotient.mk x
  congr 1
  exact hK k

end Quotient

section Hecke

variable (π₁ : Γ →* (E →L[ℂ] E)) (K : Subgroup Γ)

/-- The representation of `Γ` on linear maps from the `K`-fixed vectors to `E`, acting through
`π₁` on the target. -/
def compRep : Representation ℂ Γ (fixedSpace π₁ K →ₗ[ℂ] E) :=
  Representation.linHom (Representation.trivial ℂ Γ (fixedSpace π₁ K)) (toRep π₁)

omit [CompleteSpace E] in
theorem compRep_apply (g : Γ) (f : fixedSpace π₁ K →ₗ[ℂ] E) (x : fixedSpace π₁ K) :
    compRep π₁ K g f x = π₁ g (f x) := rfl

/-- An operator on the `K`-fixed vectors, viewed as a linear map into `E`. -/
def inclComp :
    (fixedSpace π₁ K →L[ℂ] fixedSpace π₁ K) →ₗ[ℂ] (fixedSpace π₁ K →ₗ[ℂ] E) where
  toFun a := (fixedSpace π₁ K).subtype ∘ₗ (a : fixedSpace π₁ K →ₗ[ℂ] fixedSpace π₁ K)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CompleteSpace E] in
theorem inclComp_apply (a : fixedSpace π₁ K →L[ℂ] fixedSpace π₁ K) (x : fixedSpace π₁ K) :
    inclComp π₁ K a x = (a x : E) := rfl

/-- The generators `π₁ g ∘ b` of the Hecke module, for `g : Γ` and `b` in the Hecke algebra. -/
def heckeGenerators : Set (fixedSpace π₁ K →ₗ[ℂ] E) :=
  {f | ∃ g, ∃ b ∈ heckeAlgebra π₁ K, f = compRep π₁ K g (inclComp π₁ K b)}

/-- The Hecke module: the span of the maps `π₁ g ∘ b`, for `g : Γ` and `b` in the Hecke algebra,
as a subrepresentation of `compRep π₁ K`. -/
def heckeSpan : Subrepresentation (compRep π₁ K) where
  toSubmodule := Submodule.span ℂ (heckeGenerators π₁ K)
  apply_mem_toSubmodule g := by
    have h : Submodule.span ℂ (heckeGenerators π₁ K) ≤
        (Submodule.span ℂ (heckeGenerators π₁ K)).comap (compRep π₁ K g) := by
      rw [Submodule.span_le]
      rintro _ ⟨h, b, hb, rfl⟩
      exact Submodule.subset_span ⟨g * h, b, hb, by rw [map_mul]; rfl⟩
    exact fun v hv => h hv

/-- The Hecke algebra inside the Hecke module. -/
def heckeIncl : heckeAlgebra π₁ K →ₗ[ℂ] (heckeSpan π₁ K).toSubmodule where
  toFun b := ⟨inclComp π₁ K b, Submodule.subset_span ⟨1, b, b.2, by rw [map_one]; rfl⟩⟩
  map_add' a b := Subtype.ext (map_add (inclComp π₁ K)
    (a : fixedSpace π₁ K →L[ℂ] fixedSpace π₁ K) (b : fixedSpace π₁ K →L[ℂ] fixedSpace π₁ K))
  map_smul' c b := Subtype.ext (map_smul (inclComp π₁ K) c
    (b : fixedSpace π₁ K →L[ℂ] fixedSpace π₁ K))

theorem heckeIncl_injective : Function.Injective (heckeIncl π₁ K) := by
  intro a b h
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun (congrArg Subtype.val h) x

variable {π₁ K}

theorem heckeOp_one : heckeOp π₁ K 1 = 1 := by
  ext1 x
  rw [heckeOp_apply, map_one]
  exact proj_coe x

omit [CompleteSpace E] in
/-- `inclComp π₁ K a` is fixed by `K`. -/
theorem compRep_inclComp_of_mem (a : fixedSpace π₁ K →L[ℂ] fixedSpace π₁ K) {k : Γ}
    (hk : k ∈ K) : compRep π₁ K k (inclComp π₁ K a) = inclComp π₁ K a := by
  apply LinearMap.ext
  intro x
  rw [compRep_apply, inclComp_apply]
  exact mem_fixedSpace.mp (a x).2 k hk

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

variable (π₁) in
/-- The Hecke module consists of smooth vectors. -/
theorem heckeSpan_le_smoothVectors (K : OpenSubgroup Γ) :
    (heckeSpan π₁ K.toSubgroup).toSubmodule ≤ smoothVectors (compRep π₁ K.toSubgroup) := by
  change Submodule.span ℂ _ ≤ _
  rw [Submodule.span_le]
  rintro _ ⟨g, b, _, rfl⟩
  refine (smoothSubrepresentation (compRep π₁ K.toSubgroup)).apply_mem_toSubmodule g ?_
  exact ⟨K, fun k => compRep_inclComp_of_mem b k.2⟩

variable (π₁) in
theorem isSmooth_heckeSpan (K : OpenSubgroup Γ) :
    IsSmooth (heckeSpan π₁ K.toSubgroup).toRepresentation :=
  isSmooth_toRepresentation_of_le _ (heckeSpan_le_smoothVectors π₁ K)

/-- The average over `K` of an element `f` of the Hecke module is `P_K ∘ f`. -/
theorem averageMap_heckeSpan_apply (hunit : ∀ g x y, ⟪π₁ g x, π₁ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (K : OpenSubgroup Γ) (hK : IsCompact (K : Set Γ))
    (f : (heckeSpan π₁ K.toSubgroup).toSubmodule) (x : fixedSpace π₁ K.toSubgroup) :
    ((Compact.averageMap _ (isSmooth_heckeSpan π₁ K) K hK f :
        (heckeSpan π₁ K.toSubgroup).toSubmodule) : fixedSpace π₁ K.toSubgroup →ₗ[ℂ] E) x =
      (proj π₁ K.toSubgroup ((f : fixedSpace π₁ K.toSubgroup →ₗ[ℂ] E) x) : E) := by
  let j : (heckeSpan π₁ K.toSubgroup).toSubmodule →ₗ[ℂ] E :=
    { toFun := fun f => (f : fixedSpace π₁ K.toSubgroup →ₗ[ℂ] E) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact map_averageMap hunit _ (isSmooth_heckeSpan π₁ K) K hK j (fun _ _ => rfl) f

/-- Averaging a translate of an element of the Hecke module of the form `inclComp a` gives
`inclComp (heckeOp g * a)`. -/
theorem averageMap_translate (hunit : ∀ g x y, ⟪π₁ g x, π₁ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (K : OpenSubgroup Γ) (hK : IsCompact (K : Set Γ))
    (f : (heckeSpan π₁ K.toSubgroup).toSubmodule)
    (a : fixedSpace π₁ K.toSubgroup →L[ℂ] fixedSpace π₁ K.toSubgroup)
    (hf : (f : fixedSpace π₁ K.toSubgroup →ₗ[ℂ] E) = inclComp π₁ K.toSubgroup a) (g : Γ) :
    ((Compact.averageMap _ (isSmooth_heckeSpan π₁ K) K hK
        ((heckeSpan π₁ K.toSubgroup).toRepresentation g f) :
        (heckeSpan π₁ K.toSubgroup).toSubmodule) : fixedSpace π₁ K.toSubgroup →ₗ[ℂ] E) =
      inclComp π₁ K.toSubgroup (heckeOp π₁ K.toSubgroup g * a) := by
  apply LinearMap.ext
  intro x
  rw [averageMap_heckeSpan_apply hunit K hK]
  change (proj π₁ K.toSubgroup (π₁ g ((f : fixedSpace π₁ K.toSubgroup →ₗ[ℂ] E) x)) : E) = _
  rw [hf]
  rfl

theorem averageMap_heckeIncl (hunit : ∀ g x y, ⟪π₁ g x, π₁ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (K : OpenSubgroup Γ) (hK : IsCompact (K : Set Γ)) (g : Γ)
    (b : heckeAlgebra π₁ K.toSubgroup) :
    Compact.averageMap _ (isSmooth_heckeSpan π₁ K) K hK
        ((heckeSpan π₁ K.toSubgroup).toRepresentation g (heckeIncl π₁ K.toSubgroup b)) =
      heckeIncl π₁ K.toSubgroup (⟨heckeOp π₁ K.toSubgroup g, heckeOp_mem g⟩ * b) :=
  Subtype.ext (averageMap_translate hunit K hK _ b rfl g)

/-- Every average over `K` of an element of the Hecke module comes from the Hecke algebra. -/
theorem exists_averageMap_eq (hunit : ∀ g x y, ⟪π₁ g x, π₁ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (K : OpenSubgroup Γ) (hK : IsCompact (K : Set Γ))
    (f : (heckeSpan π₁ K.toSubgroup).toSubmodule) :
    ∃ b : heckeAlgebra π₁ K.toSubgroup,
      Compact.averageMap _ (isSmooth_heckeSpan π₁ K) K hK f = heckeIncl π₁ K.toSubgroup b := by
  have key : ∀ F ∈ (heckeSpan π₁ K.toSubgroup).toSubmodule,
      ∃ b ∈ heckeAlgebra π₁ K.toSubgroup, ∀ x,
        (proj π₁ K.toSubgroup (F x) : E) = (b x : E) := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨g, b, hb, rfl⟩ := hF
      exact ⟨heckeOp π₁ K.toSubgroup g * b, mul_mem (heckeOp_mem g) hb, fun x => rfl⟩
    | zero =>
      refine ⟨0, zero_mem _, fun x => ?_⟩
      simp
    | add F F' _ _ hF hF' =>
      obtain ⟨b, hb, hbF⟩ := hF
      obtain ⟨b', hb', hbF'⟩ := hF'
      refine ⟨b + b', add_mem hb hb', fun x => ?_⟩
      rw [LinearMap.add_apply, map_add, Submodule.coe_add, hbF, hbF']
      rfl
    | smul c F _ hF =>
      obtain ⟨b, hb, hbF⟩ := hF
      refine ⟨c • b, SMulMemClass.smul_mem c hb, fun x => ?_⟩
      rw [LinearMap.smul_apply, map_smul, Submodule.coe_smul, hbF]
      rfl
  obtain ⟨b, hb, hbf⟩ := key f f.2
  refine ⟨⟨b, hb⟩, Subtype.ext (LinearMap.ext fun x => ?_)⟩
  rw [averageMap_heckeSpan_apply hunit K hK f x, hbf x]
  rfl

/-- **Irreducible quotients of the Hecke module.** For a maximal left ideal `𝔪` of the Hecke
algebra, the Hecke module has an irreducible smooth quotient whose `K`-fixed vectors contain a
copy of the quotient of the Hecke algebra by `𝔪`. -/
theorem rank_quotient_le (hunit : ∀ g x y, ⟪π₁ g x, π₁ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (K : OpenSubgroup Γ) (hK : IsCompact (K : Set Γ))
    (𝔪 : Ideal (heckeAlgebra π₁ K.toSubgroup)) (h𝔪 : 𝔪.IsMaximal) :
    ∃ (W : Type uE) (_ : AddCommGroup W) (_ : Module ℂ W) (σ : Representation ℂ Γ W),
      IsSmooth σ ∧ σ.IsIrreducible ∧
        Module.rank ℂ (heckeAlgebra π₁ K.toSubgroup ⧸ 𝔪) ≤
          Module.rank ℂ (fixedVectors σ K.toSubgroup) := by
  classical
  set U := heckeSpan π₁ K.toSubgroup with hU
  set σU := U.toRepresentation with hσU
  have hsm : IsSmooth σU := isSmooth_heckeSpan π₁ K
  set Av := Compact.averageMap σU hsm K hK with hAv
  set Φ := heckeIncl π₁ K.toSubgroup with hΦ
  set L : Submodule ℂ U.toSubmodule := (𝔪.restrictScalars ℂ).map Φ with hL
  have hΦL : ∀ b, Φ b ∈ L ↔ b ∈ 𝔪 := by
    intro b
    constructor
    · rintro ⟨i, hi, hib⟩
      rw [← heckeIncl_injective π₁ K.toSubgroup hib]
      exact hi
    · intro hb
      exact ⟨b, hb, rfl⟩
  let X : Subrepresentation σU :=
    { toSubmodule := ⨅ g : Γ, L.comap (Av ∘ₗ σU g)
      apply_mem_toSubmodule := fun h f hf => by
        rw [Submodule.mem_iInf] at hf ⊢
        intro g
        have := hf (g * h)
        rw [Submodule.mem_comap] at this ⊢
        rw [map_mul] at this
        exact this }
  have hmemX : ∀ f, f ∈ X ↔ ∀ g, Av (σU g f) ∈ L := by
    intro f
    change f ∈ ⨅ g : Γ, L.comap (Av ∘ₗ σU g) ↔ _
    simp only [Submodule.mem_iInf, Submodule.mem_comap]
    rfl
  have hone : (⟨heckeOp π₁ K.toSubgroup 1, heckeOp_mem 1⟩ : heckeAlgebra π₁ K.toSubgroup) = 1 :=
    Subtype.ext heckeOp_one
  have hΦX : ∀ b, Φ b ∈ X ↔ b ∈ 𝔪 := by
    intro b
    rw [hmemX]
    constructor
    · intro h
      have := h 1
      rw [hAv, averageMap_heckeIncl hunit K hK, hone, one_mul, hΦL] at this
      exact this
    · intro hb g
      rw [hAv, averageMap_heckeIncl hunit K hK, hΦL]
      exact 𝔪.mul_mem_left _ hb
  have hXtop : X.toSubmodule ≠ ⊤ := by
    intro h
    have h1 : Φ 1 ∈ X := by
      change Φ 1 ∈ X.toSubmodule
      rw [h]
      exact Submodule.mem_top
    rw [hΦX] at h1
    exact h𝔪.ne_top ((Ideal.eq_top_iff_one 𝔪).mpr h1)
  have hmax : ∀ Z : Subrepresentation σU, X ≤ Z → (∃ z ∈ Z, z ∉ X) → Z = ⊤ := by
    rintro Z hXZ ⟨z, hzZ, hzX⟩
    have hZav : ∀ f ∈ Z, Av f ∈ Z := fun f hf => Jacquet.FixedVectorSplitting.averageMap_mem _ hsm K hK Z hf
    let inZ : (fixedSpace π₁ K.toSubgroup →L[ℂ] fixedSpace π₁ K.toSubgroup) → Prop :=
      fun a => ∃ f ∈ Z, (f : fixedSpace π₁ K.toSubgroup →ₗ[ℂ] E) = inclComp π₁ K.toSubgroup a
    let D : Subalgebra ℂ (fixedSpace π₁ K.toSubgroup →L[ℂ] fixedSpace π₁ K.toSubgroup) :=
      { carrier := {c | ∀ a, inZ a → inZ (c * a)}
        mul_mem' := fun {c c'} hc hc' a ha => by
          have := hc _ (hc' a ha)
          rwa [← mul_assoc] at this
        one_mem' := fun a ha => by rwa [one_mul]
        add_mem' := fun {c c'} hc hc' a ha => by
          obtain ⟨f, hf, hfa⟩ := hc a ha
          obtain ⟨f', hf', hfa'⟩ := hc' a ha
          refine ⟨f + f', Z.toSubmodule.add_mem hf hf', ?_⟩
          rw [add_mul, map_add, ← hfa, ← hfa']
          rfl
        zero_mem' := fun a _ => ⟨0, Z.toSubmodule.zero_mem, by rw [zero_mul, map_zero]; rfl⟩
        algebraMap_mem' := fun r a ha => by
          obtain ⟨f, hf, hfa⟩ := ha
          refine ⟨r • f, Z.toSubmodule.smul_mem r hf, ?_⟩
          rw [← Algebra.smul_def, map_smul, ← hfa]
          rfl }
    have hD : ∀ g, heckeOp π₁ K.toSubgroup g ∈ D := by
      rintro g a ⟨f, hf, hfa⟩
      exact ⟨Av (σU g f), hZav _ (Z.apply_mem_toSubmodule g hf),
        averageMap_translate hunit K hK f a hfa g⟩
    have hBD := heckeAlgebra_le hunit D hD
    have hΦZ : ∀ c b : heckeAlgebra π₁ K.toSubgroup, Φ b ∈ Z → Φ (c * b) ∈ Z := by
      intro c b hb
      obtain ⟨f, hf, hfa⟩ := hBD c.2 b ⟨Φ b, hb, rfl⟩
      have : f = Φ (c * b) := Subtype.ext hfa
      rw [← this]
      exact hf
    obtain ⟨g, hg⟩ : ∃ g, Av (σU g z) ∉ L := by
      by_contra hcon
      push Not at hcon
      exact hzX ((hmemX z).mpr hcon)
    obtain ⟨b, hb⟩ := exists_averageMap_eq hunit K hK (σU g z)
    have hbZ : Φ b ∈ Z := by
      rw [← hb]
      exact hZav _ (Z.apply_mem_toSubmodule g hzZ)
    have hbm : b ∉ 𝔪 := by
      rw [← hΦL, ← hb]
      exact hg
    obtain ⟨y, i, hi, hyi⟩ := h𝔪.exists_inv hbm
    have h1Z : Φ 1 ∈ Z := by
      rw [← hyi, map_add]
      exact Z.toSubmodule.add_mem (hΦZ y b hbZ) (hXZ ((hΦX i).mpr hi))
    have hallZ : ∀ c, Φ c ∈ Z := fun c => by
      have := hΦZ c 1 h1Z
      rwa [mul_one] at this
    apply Subrepresentation.toSubmodule_injective
    change Z.toSubmodule = ⊤
    rw [eq_top_iff]
    rintro f -
    have hspan : Submodule.span ℂ (heckeGenerators π₁ K.toSubgroup) ≤
        Z.toSubmodule.map U.toSubmodule.subtype := by
      rw [Submodule.span_le]
      rintro _ ⟨g, c, hc, rfl⟩
      exact ⟨σU g (Φ ⟨c, hc⟩), Z.apply_mem_toSubmodule g (hallZ _), rfl⟩
    obtain ⟨f', hf', hf'f⟩ := hspan f.2
    have : f' = f := Subtype.ext hf'f
    rw [← this]
    exact hf'
  refine ⟨_, inferInstance, inferInstance, X.quotient, isSmooth_quotient hsm X,
    isIrreducible_quotient X hXtop hmax, ?_⟩
  -- the map from the Hecke algebra to the `K`-fixed vectors of the quotient
  have hfixΦ : ∀ b, X.toSubmodule.mkQ (Φ b) ∈ fixedVectors X.quotient K.toSubgroup := by
    intro b k
    change Submodule.Quotient.mk (σU (k : Γ) (Φ b)) = Submodule.Quotient.mk (Φ b)
    congr 1
    exact Subtype.ext (compRep_inclComp_of_mem (π₁ := π₁)
      (b : fixedSpace π₁ K.toSubgroup →L[ℂ] fixedSpace π₁ K.toSubgroup) k.2)
  let ψ : heckeAlgebra π₁ K.toSubgroup →ₗ[ℂ] fixedVectors X.quotient K.toSubgroup :=
    LinearMap.codRestrict _ (X.toSubmodule.mkQ ∘ₗ Φ) hfixΦ
  have hker : LinearMap.ker ψ = 𝔪.restrictScalars ℂ := by
    ext b
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, ← hΦX]
    constructor
    · intro h
      have h' := congrArg Subtype.val h
      exact (Submodule.Quotient.mk_eq_zero _).mp h'
    · intro h
      exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr h)
  calc Module.rank ℂ (heckeAlgebra π₁ K.toSubgroup ⧸ 𝔪)
      = Module.rank ℂ (heckeAlgebra π₁ K.toSubgroup ⧸ 𝔪.restrictScalars ℂ) :=
        (Submodule.Quotient.restrictScalarsEquiv ℂ 𝔪).rank_eq.symm
    _ = Module.rank ℂ (heckeAlgebra π₁ K.toSubgroup ⧸ LinearMap.ker ψ) :=
        (Submodule.quotEquivOfEq _ _ hker.symm).rank_eq
    _ = Module.rank ℂ (LinearMap.range ψ) := ψ.quotKerEquivRange.rank_eq
    _ ≤ Module.rank ℂ (fixedVectors X.quotient K.toSubgroup) := Submodule.rank_le _

end Hecke

section Main

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] {π₁ : Γ →* (E →L[ℂ] E)}

/-- In a subrepresentation of `π₁` consisting of smooth vectors, the orthogonal projection onto
the `K`-fixed vectors stays in the subrepresentation, because it is the smooth average over `K`. -/
theorem proj_mem_of_le_smoothVectors (hunit : ∀ g x y, ⟪π₁ g x, π₁ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (K : OpenSubgroup Γ) (hK : IsCompact (K : Set Γ)) (Y : Subrepresentation (toRep π₁))
    (hY : Y.toSubmodule ≤ smoothVectors (toRep π₁)) {u : E} (hu : u ∈ Y) :
    (proj π₁ K.toSubgroup u : E) ∈ Y := by
  have hsm := isSmooth_toRepresentation_of_le Y hY
  have h := map_averageMap hunit Y.toRepresentation hsm K hK Y.toSubmodule.subtype
    (fun _ _ => rfl) ⟨u, hu⟩
  change _ = (proj π₁ K.toSubgroup u : E) at h
  rw [← h]
  exact Subtype.property _

/-- **Occurrence of an irreducible admissible representation.** Let `π₁` be a strongly
continuous unitary representation of `Γ` on a nonzero Hilbert space and `C` a star-closed set
of operators commuting with `π₁`, such that `π₁` and `C` leave invariant no closed subspace
other than `⊥` and `⊤`. Suppose that the identity of `Γ` has a neighbourhood basis of compact
open subgroups, that for every compact open subgroup `K` the dimensions of the `K`-fixed
vectors of the irreducible smooth representations of `Γ` are bounded, and that irreducible
smooth representations of `Γ` are admissible. Then an irreducible admissible representation of
`Γ` has a nonzero equivariant linear map into `E`. -/
theorem exists_admissible_occurrence [Nontrivial E]
    (h1 : ∀ U ∈ nhds (1 : Γ), ∃ K : OpenSubgroup Γ, IsCompact (K : Set Γ) ∧ (K : Set Γ) ⊆ U)
    (h2 : ∀ K : OpenSubgroup Γ, IsCompact (K : Set Γ) → ∃ c : ℕ,
      ∀ (W : Type uE) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ Γ W),
        IsSmooth σ → σ.IsIrreducible → Module.rank ℂ (fixedVectors σ K.toSubgroup) ≤ c)
    (h3 : ∀ (W : Type uE) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ Γ W),
      IsSmooth σ → σ.IsIrreducible → IsAdmissible σ)
    (hunit : ∀ g x y, ⟪π₁ g x, π₁ g y⟫_ℂ = ⟪x, y⟫_ℂ) (hcont : ∀ x, Continuous fun g => π₁ g x)
    (C : Set (E →L[ℂ] E)) (hC : ∀ c ∈ C, ∀ g, c * π₁ g = π₁ g * c)
    (hCstar : ∀ c ∈ C, star c ∈ C)
    (hirr : ∀ Q : Submodule ℂ E, IsClosed (Q : Set E) → (∀ g, ∀ x ∈ Q, π₁ g x ∈ Q) →
      (∀ c ∈ C, ∀ x ∈ Q, c x ∈ Q) → Q = ⊥ ∨ Q = ⊤) :
    ∃ (V : Type uE) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Representation ℂ Γ V),
      IsAdmissible ρ ∧ ρ.IsIrreducible ∧
        ∃ j : V →ₗ[ℂ] E, j ≠ 0 ∧ ∀ g x, j (ρ g x) = π₁ g (j x) := by
  classical
  obtain ⟨K, hK, hne⟩ := exists_fixedSpace_ne_bot hunit hcont h1
  have : Nontrivial (fixedSpace π₁ K.toSubgroup) := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨N, hN⟩ := h2 K hK
  have hN' : ∀ 𝔪 : Ideal (heckeAlgebra π₁ K.toSubgroup), 𝔪.IsMaximal →
      Module.rank ℂ (heckeAlgebra π₁ K.toSubgroup ⧸ 𝔪) ≤ N := by
    intro 𝔪 h𝔪
    obtain ⟨W, _, _, σ, hσ, hσirr, hle⟩ := rank_quotient_le hunit K hK 𝔪 h𝔪
    exact hle.trans (hN W σ hσ hσirr)
  obtain ⟨M, hM0, hMfin, hMinv⟩ := OperatorAlgebra.exists_finiteDimensional_invariant
    (heckeAlgebra π₁ K.toSubgroup) (cornerOp π₁ K.toSubgroup '' C)
    (cornerOp_mul_comm C hC hCstar) (eq_bot_or_eq_top_of_invariant C hC hirr) N hN'
  -- a nonzero invariant subspace of minimal dimension
  let P : ℕ → Prop := fun n => ∃ M : Submodule ℂ (fixedSpace π₁ K.toSubgroup), M ≠ ⊥ ∧
    FiniteDimensional ℂ M ∧ (∀ b ∈ heckeAlgebra π₁ K.toSubgroup, ∀ x ∈ M, b x ∈ M) ∧
    Module.finrank ℂ M = n
  have hP : ∃ n, P n := ⟨_, M, hM0, hMfin, hMinv, rfl⟩
  obtain ⟨M₁, hM₁0, hM₁fin, hM₁inv, hM₁rank⟩ := Nat.find_spec hP
  have hmin : ∀ M₂ : Submodule ℂ (fixedSpace π₁ K.toSubgroup), M₂ ≤ M₁ → M₂ ≠ ⊥ →
      (∀ b ∈ heckeAlgebra π₁ K.toSubgroup, ∀ x ∈ M₂, b x ∈ M₂) → M₂ = M₁ := by
    intro M₂ hle h0 hinv
    have := hM₁fin
    have : FiniteDimensional ℂ M₂ := Submodule.finiteDimensional_of_le hle
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [hM₁rank]
    exact Nat.find_min' hP ⟨M₂, h0, inferInstance, hinv, rfl⟩
  -- the subrepresentation generated by `M₁`
  let Sgen : Set E := {y | ∃ g, ∃ m ∈ M₁, y = π₁ g (m : E)}
  let V : Subrepresentation (toRep π₁) :=
    { toSubmodule := Submodule.span ℂ Sgen
      apply_mem_toSubmodule := fun g => by
        have h : Submodule.span ℂ Sgen ≤ (Submodule.span ℂ Sgen).comap (toRep π₁ g) := by
          rw [Submodule.span_le]
          rintro _ ⟨h, m, hm, rfl⟩
          exact Submodule.subset_span ⟨g * h, m, hm, by rw [map_mul]; rfl⟩
        exact fun v hv => h hv }
  have hVsmooth : V.toSubmodule ≤ smoothVectors (toRep π₁) := by
    change Submodule.span ℂ Sgen ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨g, m, _, rfl⟩
    exact (smoothSubrepresentation (toRep π₁)).apply_mem_toSubmodule g ⟨K, m.2⟩
  have hprojV : ∀ v ∈ V.toSubmodule, proj π₁ K.toSubgroup v ∈ M₁ := by
    have h : Submodule.span ℂ Sgen ≤
        M₁.comap (proj π₁ K.toSubgroup : E →ₗ[ℂ] fixedSpace π₁ K.toSubgroup) := by
      rw [Submodule.span_le]
      rintro _ ⟨g, m, hm, rfl⟩
      exact hM₁inv _ (heckeOp_mem g) m hm
    exact fun v hv => h hv
  have hnv : ∀ y ∈ V.toSubmodule, y ≠ 0 → ∃ h, proj π₁ K.toSubgroup (π₁ h y) ≠ 0 := by
    intro y hy hy0
    by_contra hcon
    push Not at hcon
    apply hy0
    have hperp : Submodule.span ℂ Sgen ≤ LinearMap.ker (innerSL ℂ y).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨g, m, _, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        ← inv_inv g, ← inner_map_left hunit,
        ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, hcon, inner_zero_left]
    have := hperp hy
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at this
    exact inner_self_eq_zero.mp this
  have hVne : V.toSubmodule ≠ ⊥ := by
    obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM₁0
    intro h
    have hmV : ((m : fixedSpace π₁ K.toSubgroup) : E) ∈ V.toSubmodule :=
      Submodule.subset_span ⟨1, m, hm, by rw [map_one]; rfl⟩
    rw [h, Submodule.mem_bot] at hmV
    exact hm0 (Subtype.ext hmV)
  let ρ := V.toRepresentation
  have hρsmooth : IsSmooth ρ := isSmooth_toRepresentation_of_le V hVsmooth
  have hρirr : ρ.IsIrreducible := by
    have hne' : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
      intro h
      apply hVne
      rw [eq_bot_iff]
      intro v hv
      have hmem : (⟨v, hv⟩ : V.toSubmodule) ∈ (⊤ : Subrepresentation ρ) :=
        Submodule.mem_top (R := ℂ)
      rw [← h] at hmem
      have := (Submodule.mem_bot ℂ).mp hmem
      exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val this)
    refine { exists_pair_ne := ⟨⊥, ⊤, hne'⟩, eq_bot_or_eq_top := fun Y => ?_ }
    by_cases hY : Y = ⊥
    · exact Or.inl hY
    right
    let Y' : Subrepresentation (toRep π₁) :=
      { toSubmodule := Y.toSubmodule.map V.toSubmodule.subtype
        apply_mem_toSubmodule := fun g => by
          rintro _ ⟨u, hu, rfl⟩
          exact ⟨ρ g u, Y.apply_mem_toSubmodule g hu, rfl⟩ }
    have hY'V : Y'.toSubmodule ≤ V.toSubmodule := by
      rintro _ ⟨u, _, rfl⟩
      exact u.2
    have hY'smooth := hY'V.trans hVsmooth
    obtain ⟨u, huY, hu0⟩ : ∃ u ∈ Y, u ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hY
      apply Subrepresentation.toSubmodule_injective
      change Y.toSubmodule = ⊥
      rw [eq_bot_iff]
      intro q hq
      exact (Submodule.mem_bot ℂ).mpr (hcon q hq)
    obtain ⟨h, hh⟩ := hnv u u.2 (fun h0 => hu0 (Subtype.ext h0))
    have hwY : (proj π₁ K.toSubgroup (π₁ h u) : E) ∈ Y'.toSubmodule :=
      proj_mem_of_le_smoothVectors hunit K hK Y' hY'smooth
        (Y'.apply_mem_toSubmodule h ⟨u, huY, rfl⟩)
    have hwM : proj π₁ K.toSubgroup (π₁ h u) ∈ M₁ :=
      hprojV _ (V.apply_mem_toSubmodule h u.2)
    let M₂ : Submodule ℂ (fixedSpace π₁ K.toSubgroup) :=
      M₁ ⊓ Y'.toSubmodule.comap (fixedSpace π₁ K.toSubgroup).subtype
    have hM₂inv : ∀ b ∈ heckeAlgebra π₁ K.toSubgroup, ∀ x ∈ M₂, b x ∈ M₂ := by
      let D₂ : Subalgebra ℂ (fixedSpace π₁ K.toSubgroup →L[ℂ] fixedSpace π₁ K.toSubgroup) :=
        { carrier := {b | ∀ x ∈ M₂, b x ∈ M₂}
          mul_mem' := fun ha hb x hx => ha _ (hb x hx)
          one_mem' := fun x hx => hx
          add_mem' := fun ha hb x hx => M₂.add_mem (ha x hx) (hb x hx)
          zero_mem' := fun x _ => M₂.zero_mem
          algebraMap_mem' := fun r x hx => by
            rw [Algebra.algebraMap_eq_smul_one]
            exact M₂.smul_mem r hx }
      have hle := heckeAlgebra_le hunit D₂ (fun g x hx =>
        ⟨hM₁inv _ (heckeOp_mem g) x hx.1,
          proj_mem_of_le_smoothVectors hunit K hK Y' hY'smooth
            (Y'.apply_mem_toSubmodule g hx.2)⟩)
      exact fun b hb => hle hb
    have hM₂ : M₂ = M₁ := by
      refine hmin M₂ inf_le_left ?_ hM₂inv
      intro h0
      apply hh
      have : proj π₁ K.toSubgroup (π₁ h u) ∈ M₂ := ⟨hwM, hwY⟩
      rw [h0] at this
      exact (Submodule.mem_bot ℂ).mp this
    have hVY' : V.toSubmodule ≤ Y'.toSubmodule := by
      change Submodule.span ℂ Sgen ≤ _
      rw [Submodule.span_le]
      rintro _ ⟨g, m, hm, rfl⟩
      have hm2 : m ∈ M₂ := by
        rw [hM₂]
        exact hm
      exact Y'.apply_mem_toSubmodule g hm2.2
    apply Subrepresentation.toSubmodule_injective
    change Y.toSubmodule = ⊤
    rw [eq_top_iff]
    intro v _
    obtain ⟨v', hv', hv'v⟩ := hVY' v.2
    have : v' = v := Subtype.ext hv'v
    rw [← this]
    exact hv'
  refine ⟨V.toSubmodule, inferInstance, inferInstance, ρ, h3 _ ρ hρsmooth hρirr, hρirr,
    V.toSubmodule.subtype, ?_, fun _ _ => rfl⟩
  intro h0
  apply hVne
  rw [eq_bot_iff]
  intro v hv
  have := LinearMap.congr_fun h0 ⟨v, hv⟩
  exact (Submodule.mem_bot ℂ).mpr this

end Main

end Langlands.UnitaryOccurrence
