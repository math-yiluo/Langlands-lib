import Langlands.LocalFactor.SpectralConductorDegree
import Langlands.BaseChange.BlockDiagonalCosetConstantTerm
import Langlands.Representation.Geometric.BlockIntersectionSplitting
import Langlands.Representation.Jacquet.IwahoriModulusIndex

/-!
# Coset counts and indices for a parabolic subgroup and a parahoric subgroup

Let `K = GL_n(𝒪_E)`, `J ≤ K` an open subgroup, `w ∈ K` and `P = L U` a standard block parabolic
subgroup. The left cosets `kJ ⊆ K` lying in the double coset `P w J` are
`[K ∩ P : K ∩ P ∩ wJw⁻¹]` in number. If `wJw⁻¹` is closed under block-diagonal parts, this
index is `[K ∩ L : L ∩ wJw⁻¹] [K ∩ U : U ∩ wJw⁻¹]`, and the second factor is the inverse of the
volume of `U ∩ wJw⁻¹` for the Haar measure on `U` giving `U ∩ K` volume one. These are the
constants in the last step of the proof of Waldspurger's lemma IV 3 (i). See the paired
Markdown.
-/

noncomputable section

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace Langlands.BaseChange

open Langlands.GeneralLinear Langlands.Geometric ParabolicConstantTerm ParahoricCosetConstantTerm
  BlockDiagonalCoset

namespace ParabolicCosetIndex

/-! ### Counting cosets in a double coset -/

section Counting

variable {G : Type*} [Group G]

/-- **Counting cosets in a double coset.** Let `J ≤ K` and `H` be subgroups of a group and
`w ∈ K`. The left cosets `qJ` of `J` in `K` whose representatives lie in `H w J` are as many as
the index of `H ∩ K ∩ wJw⁻¹` in `H ∩ K`. -/
theorem ncard_setOf_mem_doubleCoset (K J H : Subgroup G) (hJK : J ≤ K) {w : G} (hw : w ∈ K) :
    {q : K ⧸ J.subgroupOf K |
        ∃ h ∈ H, ∃ j ∈ J, ((Quotient.out q : K) : G) = h * w * j}.ncard =
      (General.conjugate J w).relIndex (H ⊓ K) := by
  set A : Subgroup G := H ⊓ K
  set C : Subgroup G := General.conjugate J w
  let f : A → K ⧸ J.subgroupOf K := fun h =>
    ((⟨(h : G) * w, K.mul_mem h.2.2 hw⟩ : K) : K ⧸ J.subgroupOf K)
  have hf : ∀ a b : A, f a = f b ↔ a⁻¹ * b ∈ C.subgroupOf A := by
    intro a b
    simp only [f, QuotientGroup.eq, Subgroup.mem_subgroupOf, C, General.mem_conjugate,
      Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc]
  let e : A ⧸ C.subgroupOf A → K ⧸ J.subgroupOf K :=
    Quotient.lift f (fun a b hab => (hf a b).2 (QuotientGroup.leftRel_apply.mp hab))
  have he : Function.Injective e := by
    intro x y hxy
    induction x using QuotientGroup.induction_on with | H a => ?_
    induction y using QuotientGroup.induction_on with | H b => ?_
    exact QuotientGroup.eq.mpr ((hf a b).1 hxy)
  have hrange : Set.range e =
      {q : K ⧸ J.subgroupOf K | ∃ h ∈ H, ∃ j ∈ J, ((Quotient.out q : K) : G) = h * w * j} := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      induction x using QuotientGroup.induction_on with | H a => ?_
      obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf K)
        (⟨(a : G) * w, K.mul_mem a.2.2 hw⟩ : K)
      refine ⟨a, a.2.1, (j : K), j.2, ?_⟩
      change ((Quotient.out (QuotientGroup.mk (⟨(a : G) * w, K.mul_mem a.2.2 hw⟩ : K) :
        K ⧸ J.subgroupOf K) : K) : G) = _
      rw [hj]
      rfl
    · rintro ⟨h, hh, j, hj, hq⟩
      have hhK : h ∈ K := by
        have : h = ((Quotient.out q : K) : G) * j⁻¹ * w⁻¹ := by rw [hq]; group
        rw [this]
        exact K.mul_mem (K.mul_mem (Quotient.out q).2 (K.inv_mem (hJK hj))) (K.inv_mem hw)
      refine ⟨QuotientGroup.mk (⟨h, hh, hhK⟩ : A), ?_⟩
      change f ⟨h, hh, hhK⟩ = q
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      change ((h * w)⁻¹ * ((Quotient.out q : K) : G)) ∈ J
      rw [hq, inv_mul_cancel_left]
      exact hj
  rw [← hrange, Set.ncard_range_of_injective he]
  rfl

end Counting

/-! ### The index of a block-diagonally closed subgroup in a parabolic -/

section Parabolic

variable {R : Type*} [CommRing R] {n : ℕ} (B : BlockShape n)

/-- The block-diagonal part of a parabolic element of a set closed under block-diagonal parts
lies in the set. -/
theorem leviPart_mem_of_closed {S : Set (GeneralLinear n R)} (hS : BlockDiagonalClosed B S)
    (g : B.parabolic R) (hg : (g : GeneralLinear n R) ∈ S) :
    B.leviEmbedding R (B.leviProjection R g) ∈ S := by
  let m := B.leviProjection R g
  let u : B.parabolic R := (B.leviInParabolic R m)⁻¹ * g
  have hu : u ∈ B.unipotentRadical R := by
    change B.leviProjection R u = 1
    simp only [u, map_mul, map_inv, B.leviProjection_section, m, inv_mul_cancel]
  apply hS m ⟨u, hu⟩
  change B.leviEmbedding R m * ((B.leviEmbedding R m)⁻¹ * g.val) ∈ S
  rwa [mul_inv_cancel_left]

/-- The block-diagonal part of the elements of a subgroup `A ≤ P`, as a homomorphism to
`GL_n`. -/
def leviPart (A : Subgroup (GeneralLinear n R)) (hA : A ≤ B.parabolic R) :
    A →* GeneralLinear n R :=
  (B.leviEmbedding R).comp ((B.leviProjection R).comp (Subgroup.inclusion hA))

theorem leviPart_apply (A : Subgroup (GeneralLinear n R)) (hA : A ≤ B.parabolic R) (a : A) :
    leviPart B A hA a = B.leviEmbedding R (B.leviProjection R ⟨a, hA a.2⟩) := rfl

/-- The kernel of the block-diagonal part is the intersection with the unipotent radical. -/
theorem ker_leviPart (A : Subgroup (GeneralLinear n R)) (hA : A ≤ B.parabolic R) :
    (leviPart B A hA).ker = (B.unipotentSubgroup R).subgroupOf A := by
  ext a
  rw [MonoidHom.mem_ker, leviPart_apply, Subgroup.mem_subgroupOf, B.mem_unipotentSubgroup_iff]
  constructor
  · intro h
    have h1 : B.leviProjection R ⟨a, hA a.2⟩ = 1 :=
      B.leviEmbedding_injective R (by rw [h, map_one])
    exact ⟨hA a.2, (B.mem_unipotentRadical_iff R ⟨a, hA a.2⟩).mp h1⟩
  · rintro ⟨-, hd⟩
    have h1 : B.leviProjection R ⟨a, hA a.2⟩ = 1 := (B.mem_unipotentRadical_iff R _).mpr hd
    rw [h1, map_one]

/-- The block-diagonal parts of the elements of `X ∩ A` are the elements of `X ∩ L`, if `X` is
closed under block-diagonal parts and `X ∩ L ≤ A`. -/
theorem map_leviPart (A X : Subgroup (GeneralLinear n R)) (hA : A ≤ B.parabolic R)
    (hX : BlockDiagonalClosed B (X : Set (GeneralLinear n R)))
    (hXL : X ⊓ B.leviSubgroup R ≤ A) :
    (X.subgroupOf A).map (leviPart B A hA) = X ⊓ B.leviSubgroup R := by
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨leviPart_mem_of_closed B hX ⟨a, hA a.2⟩ (Subgroup.mem_subgroupOf.mp ha), _, rfl⟩
  · rintro ⟨hgX, m, rfl⟩
    have hgA : B.leviEmbedding R m ∈ A := hXL ⟨hgX, m, rfl⟩
    refine ⟨⟨B.leviEmbedding R m, hgA⟩, hgX, ?_⟩
    rw [leviPart_apply]
    have : (⟨B.leviEmbedding R m, hA hgA⟩ : B.parabolic R) = B.leviInParabolic R m :=
      Subtype.ext (by simp)
    rw [this, B.leviProjection_section]

/-- **The index in a parabolic.** Let `H ≤ K` be subgroups of `GL_n(R)`, both closed under
block-diagonal parts for the standard parabolic `P = L U` of the block shape `B`. Then
`[K ∩ P : H ∩ P] = [K ∩ L : H ∩ L] [K ∩ U : H ∩ U]`. -/
theorem relIndex_parabolic_eq_mul {K H : Subgroup (GeneralLinear n R)} (hHK : H ≤ K)
    (hK : BlockDiagonalClosed B (K : Set (GeneralLinear n R)))
    (hH : BlockDiagonalClosed B (H : Set (GeneralLinear n R))) :
    H.relIndex (K ⊓ B.parabolic R) =
      H.relIndex (K ⊓ B.leviSubgroup R) * H.relIndex (K ⊓ B.unipotentSubgroup R) := by
  set A := K ⊓ B.parabolic R with hAdef
  have hA : A ≤ B.parabolic R := inf_le_right
  have hLA : ∀ X : Subgroup (GeneralLinear n R), X ≤ K → X ⊓ B.leviSubgroup R ≤ A := by
    rintro X hX g ⟨hgX, m, rfl⟩
    exact ⟨hX hgX, by simpa using (B.leviInParabolic R m).2⟩
  have hUA : B.unipotentSubgroup R ⊓ A = K ⊓ B.unipotentSubgroup R := by
    ext g
    constructor
    · rintro ⟨hU, hK', -⟩
      exact ⟨hK', hU⟩
    · rintro ⟨hK', hU⟩
      exact ⟨hU, hK', ((B.mem_unipotentSubgroup_iff R g).mp hU).1⟩
  set π := leviPart B A hA
  set X := H.subgroupOf A
  have hmul := Subgroup.relIndex_mul_relIndex X (X ⊔ π.ker) ⊤ le_sup_left le_top
  have hchain : H.relIndex A = X.relIndex (X ⊔ π.ker) * (X ⊔ π.ker).relIndex ⊤ := by
    rw [hmul, Subgroup.relIndex_top_right]
    rfl
  have h2 : (X ⊔ π.ker).relIndex ⊤ = H.relIndex (K ⊓ B.leviSubgroup R) := by
    have h := Subgroup.relIndex_map_map π X ⊤
    rw [top_sup_eq] at h
    rw [← h, map_leviPart B A H hA hH (hLA H hHK)]
    have hKtop : (⊤ : Subgroup A) = K.subgroupOf A := by
      ext a
      simp only [Subgroup.mem_top, true_iff, Subgroup.mem_subgroupOf]
      exact a.2.1
    rw [hKtop, map_leviPart B A K hA hK (hLA K le_rfl), ← Subgroup.inf_relIndex_right (H ⊓ _),
      ← Subgroup.inf_relIndex_right H]
    congr 1
    ext g
    simp only [Subgroup.mem_inf]
    tauto
  have h3 : X.relIndex (X ⊔ π.ker) = H.relIndex (K ⊓ B.unipotentSubgroup R) := by
    rw [Langlands.LocalFactor.SpectralConductor.relIndex_sup_normal, ker_leviPart,
      ← Subgroup.relIndex_map_map_of_injective _ _ A.subtype_injective,
      Subgroup.subgroupOf_map_subtype, Subgroup.subgroupOf_map_subtype, hUA,
      ← Subgroup.inf_relIndex_right (H ⊓ A), ← Subgroup.inf_relIndex_right H]
    congr 1
    ext g
    simp only [Subgroup.mem_inf, hAdef]
    constructor
    · rintro ⟨⟨hgH, -, -⟩, hgK, hgU⟩
      exact ⟨hgH, hgK, hgU⟩
    · rintro ⟨hgH, hgK, hgU⟩
      exact ⟨⟨hgH, hgK, ((B.mem_unipotentSubgroup_iff R g).mp hgU).1⟩, hgK, hgU⟩
  rw [hchain, h2, h3, mul_comm]

/-- The index of a product of subgroups of a product of groups is the product of the
indices. -/
theorem index_pi {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Group (β i)]
    (H : ∀ i, Subgroup (β i)) :
    (Subgroup.pi Set.univ H).index = ∏ i, (H i).index := by
  simp_rw [Subgroup.index, ← Nat.card_pi]
  refine Nat.card_congr
    ((Quotient.congrRight (fun x y ↦ ?_)).trans (Setoid.piQuotientEquiv _).symm)
  rw [QuotientGroup.leftRel_pi]

/-- **The index in the Levi subgroup.** If `K` and `H` meet the block-diagonal matrices in the
products of subgroups `K_i` and `H_i` of the diagonal blocks, then
`[K ∩ L : H ∩ L] = ∏_i [K_i : H_i ∩ K_i]`. -/
theorem relIndex_leviSubgroup_eq_prod (K H : Subgroup (GeneralLinear n R))
    (Kb Hb : ∀ i : Fin B.length, Subgroup (GeneralLinear (B.size i) R))
    (hK : ∀ ℓ : B.Levi R, B.leviEmbedding R ℓ ∈ K ↔ ∀ i, ℓ i ∈ Kb i)
    (hH : ∀ ℓ : B.Levi R, B.leviEmbedding R ℓ ∈ H ↔ ∀ i, ℓ i ∈ Hb i) :
    H.relIndex (K ⊓ B.leviSubgroup R) = ∏ i, (Hb i).relIndex (Kb i) := by
  have hKc : K.comap (B.leviEmbedding R) = Subgroup.pi Set.univ Kb := by
    ext ℓ
    simp [Subgroup.mem_pi, hK]
  have hHc : H.comap (B.leviEmbedding R) = Subgroup.pi Set.univ Hb := by
    ext ℓ
    simp [Subgroup.mem_pi, hH]
  have h1 : H.relIndex (K ⊓ B.leviSubgroup R) =
      (Subgroup.pi Set.univ Hb).relIndex (Subgroup.pi Set.univ Kb) := by
    rw [← hKc, ← hHc, Subgroup.relIndex_comap, Subgroup.map_comap_eq, inf_comm]
    rfl
  let Φ : (∀ i, Kb i) →* B.Levi R :=
    { toFun := fun x i => (x i : GeneralLinear (B.size i) R)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hΦ : Φ.range = Subgroup.pi Set.univ Kb := by
    ext g
    constructor
    · rintro ⟨x, rfl⟩ i _
      exact (x i).2
    · intro hg
      exact ⟨fun i => ⟨g i, hg i (Set.mem_univ i)⟩, rfl⟩
  have hcomap : (Subgroup.pi Set.univ Hb).comap Φ =
      Subgroup.pi Set.univ (fun i => (Hb i).subgroupOf (Kb i)) := by
    ext x
    simp [Subgroup.mem_pi, Subgroup.mem_subgroupOf, Φ]
  rw [h1, ← hΦ, ← Subgroup.index_comap, hcomap, index_pi]
  rfl

end Parabolic

/-! ### The volume of a subgroup of the unipotent radical -/

section Measure

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape n)
  [MeasurableSpace (B.unipotentRadical E)] [BorelSpace (B.unipotentRadical E)]

/-- **Volumes in the unipotent radical.** For an open subgroup `H ≤ K = GL_n(𝒪_E)`, the Haar
measure on `U` giving `U ∩ K` volume one gives `U ∩ H` the volume `[K ∩ U : H ∩ U]⁻¹`. -/
theorem relIndex_mul_standardRadicalHaar_real (H : Subgroup (GeneralLinear n E))
    (hH : IsOpen (H : Set (GeneralLinear n E))) (hHK : H ≤ standardMaximalCompact E n) :
    (H.relIndex (standardMaximalCompact E n ⊓ B.unipotentSubgroup E) : ℝ) *
      (standardRadicalHaar E B).real {u | ((u : B.parabolic E) : GeneralLinear n E) ∈ H} =
        1 := by
  set K := standardMaximalCompact E n
  let ι : B.unipotentRadical E →* GeneralLinear n E :=
    (B.parabolic E).subtype.comp (B.unipotentRadical E).subtype
  have hcont : Continuous ι := continuous_subtype_val.comp continuous_subtype_val
  set V := H.comap ι
  set W := K.comap ι
  have hVW : V ≤ W := Subgroup.comap_mono hHK
  have hrange : ι.range = B.unipotentSubgroup E := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    rfl
  have hidx : V.relIndex W = H.relIndex (K ⊓ B.unipotentSubgroup E) := by
    rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq, hrange, inf_comm]
  have hne : V.relIndex W ≠ 0 := by
    have := finite_quotient E H hH
    exact Subgroup.relIndex_comap_ne_zero ι (Subgroup.index_ne_zero_of_finite)
  have : (V.subgroupOf W).FiniteIndex := ⟨hne⟩
  have hV : MeasurableSet (V : Set (B.unipotentRadical E)) :=
    (hH.preimage hcont).measurableSet
  have key := Langlands.Jacquet.relIndex_mul_measure (standardRadicalHaar E B) V W hVW hV
  have hW : standardRadicalHaar E B (W : Set (B.unipotentRadical E)) = 1 :=
    standardRadicalHaar_radicalCompact E B
  rw [hW] at key
  have := congrArg ENNReal.toReal key
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one, hidx] at this
  exact this

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace (B.unipotentRadical E)]
  [BorelSpace (B.unipotentRadical E)] in
/-- `K = GL_n(𝒪_E)` is closed under block-diagonal parts. -/
theorem blockDiagonalClosed_standardMaximalCompact :
    BlockDiagonalClosed B (standardMaximalCompact E n : Set (GeneralLinear n E)) :=
  blockDiagonalClosed_entrywiseSet B
    (fun _ _ => ((ValuativeRel.valuation E).integer : Set E))
    (fun _ _ => ((ValuativeRel.valuation E).integer : Set E))
    (fun _ _ => Subring.zero_mem _) (fun _ _ => Subring.zero_mem _)

/-- **The constant attached to a double coset.** Let `J ≤ K = GL_n(𝒪_E)` be open and `w ∈ K`,
and suppose that `wJw⁻¹` is closed under block-diagonal parts. Then the number of cosets
`qJ ⊆ K` with representative in `P w J`, times the volume of `{u ∈ U | w⁻¹ u w ∈ J}`, is
`[K ∩ L : L ∩ wJw⁻¹]`. -/
theorem ncard_mul_standardRadicalHaar_real (J : Subgroup (GeneralLinear n E))
    (hJ : IsOpen (J : Set (GeneralLinear n E))) (hJK : J ≤ standardMaximalCompact E n)
    {w : GeneralLinear n E} (hw : w ∈ standardMaximalCompact E n)
    (hcl : BlockDiagonalClosed B (General.conjugate J w : Set (GeneralLinear n E))) :
    ({q : standardMaximalCompact E n ⧸ J.subgroupOf (standardMaximalCompact E n) |
        ∃ p ∈ B.parabolic E, ∃ j ∈ J,
          ((Quotient.out q : standardMaximalCompact E n) : GeneralLinear n E) = p * w * j}.ncard :
        ℝ) *
      (standardRadicalHaar E B).real
        {u : B.unipotentRadical E | w⁻¹ * ((u : B.parabolic E) : GeneralLinear n E) * w ∈ J} =
      ((General.conjugate J w).relIndex
        (standardMaximalCompact E n ⊓ B.leviSubgroup E) : ℝ) := by
  set K := standardMaximalCompact E n
  set H := General.conjugate J w
  have hHK : H ≤ K := by
    intro x hx
    rw [General.mem_conjugate] at hx
    have : x = w * (w⁻¹ * x * w) * w⁻¹ := by group
    rw [this]
    exact K.mul_mem (K.mul_mem hw (hJK hx)) (K.inv_mem hw)
  have hHopen : IsOpen (H : Set (GeneralLinear n E)) := by
    have : (H : Set (GeneralLinear n E)) = (fun x => w⁻¹ * x * w) ⁻¹' (J : Set _) := by
      ext x
      simp [H]
    rw [this]
    exact hJ.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  rw [ncard_setOf_mem_doubleCoset K J (B.parabolic E) hJK hw, inf_comm,
    relIndex_parabolic_eq_mul B hHK (blockDiagonalClosed_standardMaximalCompact E B) hcl]
  have hset : {u : B.unipotentRadical E |
      w⁻¹ * ((u : B.parabolic E) : GeneralLinear n E) * w ∈ J} =
      {u : B.unipotentRadical E | ((u : B.parabolic E) : GeneralLinear n E) ∈ H} := by
    ext u
    simp [H]
  rw [hset, Nat.cast_mul, mul_assoc, relIndex_mul_standardRadicalHaar_real E B H hHopen hHK,
    mul_one]

end Measure

end ParabolicCosetIndex

open ParabolicCosetIndex

universe u

/-- **Coset counts and indices for a parabolic and a parahoric subgroup** (the constants in the
proof of Waldspurger 1991, lemma IV 3 (i)).

1. In a group, for subgroups `J ≤ K`, `H` and `w ∈ K`, the cosets `qJ` of `J` in `K` with
   representative in `H w J` are `[H ∩ K : H ∩ K ∩ wJw⁻¹]` in number.
2. Let `P = L U` be the standard parabolic subgroup of `GL_n(R)` of a block shape. If `H ≤ K`
   are both closed under block-diagonal parts, then
   `[K ∩ P : H ∩ P] = [K ∩ L : H ∩ L] [K ∩ U : H ∩ U]`.
3. If `K` and `H` meet the block-diagonal matrices in products of subgroups `K_i`, `H_i` of
   the diagonal blocks, then `[K ∩ L : H ∩ L] = ∏_i [K_i : K_i ∩ H_i]`.
4. For a nonarchimedean local field `E`, `K = GL_n(𝒪_E)` and an open subgroup `H ≤ K`, the Haar
   measure on `U` giving `U ∩ K` volume one gives `U ∩ H` volume `[K ∩ U : H ∩ U]⁻¹`.
5. For `J ≤ K` open and `w ∈ K` with `wJw⁻¹` closed under block-diagonal parts, the number of
   cosets `qJ ⊆ K` with representative in `P w J`, times the volume of
   `{u ∈ U | w⁻¹ u w ∈ J}`, is `[K ∩ L : L ∩ wJw⁻¹]`. -/
def ParabolicCosetIndexStatement : Prop :=
  (∀ (G : Type u) [Group G] (K J H : Subgroup G), J ≤ K → ∀ w ∈ K,
    {q : K ⧸ J.subgroupOf K | ∃ h ∈ H, ∃ j ∈ J, ((Quotient.out q : K) : G) = h * w * j}.ncard =
      (General.conjugate J w).relIndex (H ⊓ K)) ∧
  (∀ (R : Type u) [CommRing R] (n : ℕ) (B : BlockShape n) (K H : Subgroup (GeneralLinear n R)),
    H ≤ K → BlockDiagonalClosed B (K : Set (GeneralLinear n R)) →
      BlockDiagonalClosed B (H : Set (GeneralLinear n R)) →
        H.relIndex (K ⊓ B.parabolic R) =
          H.relIndex (K ⊓ B.leviSubgroup R) * H.relIndex (K ⊓ B.unipotentSubgroup R)) ∧
  (∀ (R : Type u) [CommRing R] (n : ℕ) (B : BlockShape n) (K H : Subgroup (GeneralLinear n R))
    (Kb Hb : ∀ i : Fin B.length, Subgroup (GeneralLinear (B.size i) R)),
    (∀ ℓ : B.Levi R, B.leviEmbedding R ℓ ∈ K ↔ ∀ i, ℓ i ∈ Kb i) →
      (∀ ℓ : B.Levi R, B.leviEmbedding R ℓ ∈ H ↔ ∀ i, ℓ i ∈ Hb i) →
        H.relIndex (K ⊓ B.leviSubgroup R) = ∏ i, (Hb i).relIndex (Kb i)) ∧
  ∀ (E : Type u) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (n : ℕ) (B : BlockShape n) [MeasurableSpace (B.unipotentRadical E)]
    [BorelSpace (B.unipotentRadical E)],
    (∀ H : Subgroup (GeneralLinear n E), IsOpen (H : Set (GeneralLinear n E)) →
      H ≤ standardMaximalCompact E n →
        (H.relIndex (standardMaximalCompact E n ⊓ B.unipotentSubgroup E) : ℝ) *
          (standardRadicalHaar E B).real
            {u | ((u : B.parabolic E) : GeneralLinear n E) ∈ H} = 1) ∧
    ∀ J : Subgroup (GeneralLinear n E), IsOpen (J : Set (GeneralLinear n E)) →
      J ≤ standardMaximalCompact E n → ∀ w ∈ standardMaximalCompact E n,
        BlockDiagonalClosed B (General.conjugate J w : Set (GeneralLinear n E)) →
          ({q : standardMaximalCompact E n ⧸ J.subgroupOf (standardMaximalCompact E n) |
              ∃ p ∈ B.parabolic E, ∃ j ∈ J,
                ((Quotient.out q : standardMaximalCompact E n) : GeneralLinear n E) =
                  p * w * j}.ncard : ℝ) *
            (standardRadicalHaar E B).real
              {u : B.unipotentRadical E |
                w⁻¹ * ((u : B.parabolic E) : GeneralLinear n E) * w ∈ J} =
            ((General.conjugate J w).relIndex
              (standardMaximalCompact E n ⊓ B.leviSubgroup E) : ℝ)

theorem parabolicCosetIndex : ParabolicCosetIndexStatement.{u} :=
  ⟨fun _ _ K J H hJK _ hw => ncard_setOf_mem_doubleCoset K J H hJK hw,
    fun _ _ _ B _ _ hHK hK hH => relIndex_parabolic_eq_mul B hHK hK hH,
    fun _ _ _ B K H Kb Hb hK hH => relIndex_leviSubgroup_eq_prod B K H Kb Hb hK hH,
    fun E _ _ _ _ _ B _ _ => ⟨fun H hH hHK => relIndex_mul_standardRadicalHaar_real E B H hH hHK,
      fun _ hJ hJK _ hw hcl => ncard_mul_standardRadicalHaar_real E B _ hJ hJK hw hcl⟩⟩

end Langlands.BaseChange
