import Langlands.Geometry.Building.PositiveDepth.Statement
import Langlands.Geometry.Building.KPMoyPrasadLieLatticeStatements
import Langlands.Geometry.Building.MoyPrasadTopology
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerOpenProof
import Langlands.Group.CharacterAnnihilatorTransport

/-!
# Proof of the positive-depth consumer reduction

`positiveDepthConsumerReduction` proves `PositiveDepthConsumerReductionStatement`: KP Theorem
13.5.1 (1) for the constructed groups and lattices, the description of `𝔤_{x,r}` in KP 13.3.3, the
periodicity of KP 13.3.1 and the left continuity of `r ↦ 𝔤_{x,r}` imply
`PositiveDepthConsumerStatement`.

* `positiveDepth_quotient` (parts (a), (c)): the homomorphism `φ` of KP Theorem 13.5.1 (1) has
  kernel `P_{x,s}`, so it induces `P_{x,r}/P_{x,s} ≃* 𝔤_{x,r}/𝔤_{x,s}`; the quotient is finite
  because `P_{x,s}` is an open subgroup of the compact group `P_{x,r}`; characters are transported
  by `HarishChandraSchwartz.characterPullbackEquiv`.
* `exists_positiveDepthPlus_eq`: for `r > 0` there is `s > r` satisfying one of the alternatives of
  KP §13.5 with `P_{x,r+} = P_{x,s}` and `𝔤_{x,r+} = 𝔤_{x,s}`. For the groups, `P_{x,r+}` is open
  in the compact group `P_{x,r}`, hence compact, and covered by the directed open family
  `P_{x,s}`, `s > r`; for the lattices, `𝔤_{x,r+}` is a submodule of the finitely generated
  `𝒪`-module `𝔤_{x,r}`, hence finitely generated, and lies below the directed supremum of the
  `𝔤_{x,s}`, `s > r`.
* `positiveDepth_graded` (parts (b), (d)): apply KP Theorem 13.5.1 (1) to that `s`; identify
  `𝔤_{x,r}` and `𝔤_{x,r+}` with the lattices of the filtration data of KP 13.3.3; and obtain the
  dual description from `LieFiltrationData.dualGradedLieLinearEquiv` and
  `HarishChandraSchwartz.bijective_compAddMonoidHom_linearMap`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

/-! ### Generic lemmas -/

section Generic

/-- For an antitone family of subgroups indexed by `ℝ≥0`, membership in the supremum over
`s > r` is membership in one of them. -/
theorem mem_biSup_gt_of_antitone_subgroup {Γ : Type*} [Group Γ] {f : ℝ≥0 → Subgroup Γ}
    (hf : Antitone f) {r : ℝ≥0} {g : Γ} :
    g ∈ ⨆ (s : ℝ≥0) (_ : r < s), f s ↔ ∃ s, r < s ∧ g ∈ f s := by
  have : Nonempty {s : ℝ≥0 // r < s} := ⟨⟨r + 1, lt_add_one r⟩⟩
  rw [iSup_subtype', Subgroup.mem_iSup_of_directed]
  · exact ⟨fun ⟨s, hs⟩ => ⟨s.1, s.2, hs⟩, fun ⟨s, hs, h⟩ => ⟨⟨s, hs⟩, h⟩⟩
  · intro s s'
    exact ⟨⟨min s.1 s'.1, lt_min s.2 s'.2⟩, hf (min_le_left _ _), hf (min_le_right _ _)⟩

/-- A finitely generated submodule below the supremum over `s > r` of an antitone family of
submodules lies in one member of the family. -/
theorem exists_le_of_fg_le_biSup_gt {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {f : ℝ≥0 → Submodule R M} (hf : Antitone f) {r : ℝ≥0} {K : Submodule R M} (hK : K.FG)
    (hle : K ≤ ⨆ (s : ℝ≥0) (_ : r < s), f s) : ∃ s, r < s ∧ K ≤ f s := by
  have hc := (isCompactElement_iff_le_of_directed_sSup_le K).1 ((Submodule.fg_iff_compact K).1 hK)
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hc (Set.range fun s : {s : ℝ≥0 // r < s} => f s)
    (Set.range_nonempty_iff_nonempty.2 ⟨⟨r + 1, lt_add_one r⟩⟩)
    (directedOn_range.2 fun s s' =>
      ⟨⟨min s.1 s'.1, lt_min s.2 s'.2⟩, hf (min_le_left _ _), hf (min_le_right _ _)⟩)
    (by rw [sSup_range]; rwa [iSup_subtype'] at hle)
  exact ⟨s.1, s.2, hs⟩

section QuotientTransport

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- For submodules with `A = A'` (as sets), the map `A → A'/(B' ∩ A')`, `X ↦ [X]`. -/
def quotientTransportHom (A A' B' : Submodule R M) (hA : ∀ X, X ∈ A ↔ X ∈ A') :
    A.toAddSubgroup →+ A' ⧸ B'.comap A'.subtype :=
  (B'.comap A'.subtype).mkQ.toAddMonoidHom.comp
    (AddMonoidHom.mk' (fun X => ⟨X.1, (hA X.1).1 X.2⟩) fun _ _ => rfl)

/-- `quotientTransportHom` sends `X` to the class of `X`. -/
theorem quotientTransportHom_apply (A A' B' : Submodule R M) (hA : ∀ X, X ∈ A ↔ X ∈ A')
    (X : A.toAddSubgroup) :
    quotientTransportHom A A' B' hA X = Submodule.Quotient.mk ⟨X.1, (hA X.1).1 X.2⟩ :=
  rfl

/-- `quotientTransportHom` is surjective. -/
theorem quotientTransportHom_surjective (A A' B' : Submodule R M) (hA : ∀ X, X ∈ A ↔ X ∈ A') :
    Function.Surjective (quotientTransportHom A A' B' hA) := by
  intro q
  obtain ⟨Y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨⟨Y.1, (hA Y.1).2 Y.2⟩, rfl⟩

/-- The kernel of `quotientTransportHom` is `B ∩ A` when `B = B'` as sets. -/
theorem ker_quotientTransportHom (A B A' B' : Submodule R M) (hA : ∀ X, X ∈ A ↔ X ∈ A')
    (hB : ∀ X, X ∈ B ↔ X ∈ B') :
    (quotientTransportHom A A' B' hA).ker = B.toAddSubgroup.addSubgroupOf A.toAddSubgroup := by
  ext X
  rw [AddMonoidHom.mem_ker, quotientTransportHom_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.subtype_apply, AddSubgroup.mem_addSubgroupOf,
    Submodule.mem_toAddSubgroup, hB]

/-- For submodules with `A = A'` and `B = B'` (as sets), the identity on representatives
`A/(B ∩ A) ≃ A'/(B' ∩ A')`. -/
def quotientTransportEquiv (A B A' B' : Submodule R M) (hA : ∀ X, X ∈ A ↔ X ∈ A')
    (hB : ∀ X, X ∈ B ↔ X ∈ B') :
    A.toAddSubgroup ⧸ B.toAddSubgroup.addSubgroupOf A.toAddSubgroup ≃+
      A' ⧸ B'.comap A'.subtype :=
  HarishChandraSchwartz.quotientAddEquivOfKer (quotientTransportHom A A' B' hA)
    (quotientTransportHom_surjective A A' B' hA) (ker_quotientTransportHom A B A' B' hA hB)

/-- `quotientTransportEquiv` sends the class of `X` to the class of `X`. -/
theorem quotientTransportEquiv_mk (A B A' B' : Submodule R M) (hA : ∀ X, X ∈ A ↔ X ∈ A')
    (hB : ∀ X, X ∈ B ↔ X ∈ B') (X : A.toAddSubgroup) :
    quotientTransportEquiv A B A' B' hA hB (QuotientAddGroup.mk X) =
      Submodule.Quotient.mk ⟨X.1, (hA X.1).1 X.2⟩ :=
  rfl

end QuotientTransport

end Generic

/-! ### Real indices of the filtration data -/

namespace ParahoricBuildingData.LieFiltrationData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} (L : P.LieFiltrationData)

/-- On non-negative indices, `𝔤_{x,r+}` for real `r` is the original `𝔤_{x,r+}`. -/
theorem lieFiltrationPlusReal_coe (x : P.Apartment) (r : ℝ≥0) :
    L.lieFiltrationPlusReal x r = L.lieFiltrationPlus x r := by
  refine le_antisymm (iSup₂_le fun s hs => ?_) (iSup₂_le fun s hs => ?_)
  · have hs0 : 0 ≤ s := r.2.trans hs.le
    lift s to ℝ≥0 using hs0
    rw [lieFiltrationReal_coe]
    exact L.lieFiltration_le_lieFiltrationPlus x (NNReal.coe_lt_coe.1 hs)
  · rw [← lieFiltrationReal_coe]
    exact L.lieFiltrationReal_le_lieFiltrationPlusReal x (NNReal.coe_lt_coe.2 hs)

end ParahoricBuildingData.LieFiltrationData

/-! ### The constructed groups and lattices -/

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

/-- The underlying scheme of `G` is affine, as `G` is affine over `Spec F`. -/
local instance positiveDepthAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
/-- The topology `rationalPointTopology` on `G(F)`, under which `P_{x,r}` is open and compact. -/
local instance positiveDepthAmbientTopology : TopologicalSpace (rationalPoints G) :=
  rationalPointTopology F G.X

/-- `s ↦ P_{x,s}` is decreasing. -/
theorem positiveDepthGroup_antitone (x : P.Apartment) : Antitone (P.positiveDepthGroup x) :=
  (P.minimalCongruentCentralizerFiltration (minimalCongruentCentralizerOrder F G P)).moyPrasad_antitone x

/-- `P_{x,r}` is open in `G(F)`. -/
theorem isOpen_positiveDepthGroup (hP : P.SatisfiesApartmentAxioms) (x : P.Apartment)
    (r : ℝ≥0) : IsOpen (P.positiveDepthGroup x r : Set (rationalPoints G)) :=
  (P.minimalCongruentCentralizerFiltration (minimalCongruentCentralizerOrder F G P)).isOpen_moyPrasad
    hP.topologyCompatible
    (minimalCongruentCentralizerOpen F G P (minimalCongruentCentralizerOrder F G P)) x r

/-- `P_{x,r}` is compact. -/
theorem isCompact_positiveDepthGroup (hP : P.SatisfiesApartmentAxioms) (x : P.Apartment)
    (r : ℝ≥0) : IsCompact (P.positiveDepthGroup x r : Set (rationalPoints G)) :=
  (P.minimalCongruentCentralizerFiltration (minimalCongruentCentralizerOrder F G P)).isCompact_moyPrasad
    hP (minimalCongruentCentralizerOpen F G P (minimalCongruentCentralizerOrder F G P)) x r

/-- `P_{x,s} ∩ P_{x,r}` has finite index in `P_{x,r}`: it is an open subgroup of the compact
group `P_{x,r}`. -/
theorem finite_quotient_positiveDepthGroup (hP : P.SatisfiesApartmentAxioms) (x : P.Apartment)
    (r s : ℝ≥0) :
    Finite (P.positiveDepthGroup x r ⧸ (P.positiveDepthGroup x s).subgroupOf
      (P.positiveDepthGroup x r)) := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have : CompactSpace (P.positiveDepthGroup x r) :=
    isCompact_iff_compactSpace.mp (P.isCompact_positiveDepthGroup hP x r)
  exact Subgroup.quotient_finite_of_isOpen _
    (Subgroup.subgroupOf_isOpen _ _ (P.isOpen_positiveDepthGroup hP x s))

/-- `P_{x,r+} = ⋃_{s > r} P_{x,s}` already lies in one `P_{x,s}` with `s > r`: it is an open,
hence closed, subgroup of the compact group `P_{x,r}`, covered by the directed family of open
subgroups `P_{x,s}`. -/
theorem exists_positiveDepthGroupPlus_le (hP : P.SatisfiesApartmentAxioms) (x : P.Apartment)
    (r : ℝ≥0) : ∃ s, r < s ∧ P.positiveDepthGroupPlus x r ≤ P.positiveDepthGroup x s := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have hmem : ∀ g, g ∈ P.positiveDepthGroupPlus x r ↔ ∃ s, r < s ∧ g ∈ P.positiveDepthGroup x s :=
    fun g => mem_biSup_gt_of_antitone_subgroup (P.positiveDepthGroup_antitone x)
  have hopen : IsOpen (P.positiveDepthGroupPlus x r : Set (rationalPoints G)) :=
    Subgroup.isOpen_mono (fun g hg => (hmem g).2 ⟨r + 1, lt_add_one r, hg⟩)
      (P.isOpen_positiveDepthGroup hP x (r + 1))
  have hcompact : IsCompact (P.positiveDepthGroupPlus x r : Set (rationalPoints G)) :=
    (P.isCompact_positiveDepthGroup hP x r).of_isClosed_subset
      (Subgroup.isClosed_of_isOpen _ hopen)
      (fun g hg => by
        obtain ⟨s, hs, hg⟩ := (hmem g).1 hg
        exact P.positiveDepthGroup_antitone x hs.le hg)
  have : Nonempty {s : ℝ≥0 // r < s} := ⟨⟨r + 1, lt_add_one r⟩⟩
  obtain ⟨s, hs⟩ := hcompact.elim_directed_cover
    (fun s : {s : ℝ≥0 // r < s} => (P.positiveDepthGroup x s.1 : Set (rationalPoints G)))
    (fun s => P.isOpen_positiveDepthGroup hP x s.1)
    (fun g hg => by
      obtain ⟨s, hs, hg⟩ := (hmem g).1 hg
      exact Set.mem_iUnion.2 ⟨⟨s, hs⟩, hg⟩)
    (fun s s' => ⟨⟨min s.1 s'.1, lt_min s.2 s'.2⟩,
      P.positiveDepthGroup_antitone x (min_le_left _ _),
      P.positiveDepthGroup_antitone x (min_le_right _ _)⟩)
  exact ⟨s.1, s.2, hs⟩

/-- `P_{x,s} ≤ P_{x,r+}` for `r < s`. -/
theorem positiveDepthGroup_le_positiveDepthGroupPlus (x : P.Apartment) {r s : ℝ≥0}
    (hrs : r < s) : P.positiveDepthGroup x s ≤ P.positiveDepthGroupPlus x r :=
  fun _ hg => (mem_biSup_gt_of_antitone_subgroup (P.positiveDepthGroup_antitone x)).2 ⟨s, hrs, hg⟩

/-! ### Part (a), (c): the quotients `P_{x,r}/P_{x,s}` -/

/-- Parts (a) and (c) of `PositiveDepthConsumerStatement`, from KP Theorem 13.5.1 (1). -/
theorem positiveDepth_quotient (hIso : MinimalCongruentMoyPrasadIsomorphismStatement.{u})
    (hG : MoyPrasadModelStatement.{u}) (hP : P.SatisfiesApartmentAxioms) (x : P.Apartment)
    (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (halt : MoyPrasadAlternative F G r s) :
    let H := P.positiveDepthGroup x r
    let N := (P.positiveDepthGroup x s).subgroupOf H
    let Q := P.positiveDepthLieQuotient hG hP x r s
    ∃ hN : N.Normal,
      letI : N.Normal := hN
      (∀ a b : H ⧸ N, a * b = b * a) ∧ Finite (H ⧸ N) ∧ Finite Q ∧
      Nat.card (H ⧸ N) = Nat.card Q ∧
      ∃ φ : H →* Multiplicative Q,
        Function.Surjective φ ∧ φ.ker = N ∧
        (∃ e : H ⧸ N ≃* Multiplicative Q, ∀ g : H, e (g : H ⧸ N) = φ g) ∧
        ∃ T : AddChar Q ℂ ≃* HarishChandraSchwartz.characterAnnihilator N,
          ∀ (ψ : AddChar Q ℂ) (g : H),
            (((T ψ : H →* ℂˣ) g : ℂˣ) : ℂ) = ψ (Multiplicative.toAdd (φ g)) := by
  intro H N Q
  obtain ⟨φ, hφ, hker⟩ : HasMoyPrasadQuotientIso H (P.positiveDepthGroup x s)
      (P.positiveDepthLie hG hP x r).toAddSubgroup (P.positiveDepthLie hG hP x s).toAddSubgroup :=
    hIso F G P hG hP (minimalCongruentCentralizerOrder F G P) x r s hr hrs halt
  have hN : ((P.positiveDepthGroup x s).subgroupOf H).Normal := hker ▸ φ.normal_ker
  let e : H ⧸ N ≃* Multiplicative Q := HarishChandraSchwartz.quotientMulEquivOfKer φ hφ hker
  have hfin : Finite (H ⧸ N) := P.finite_quotient_positiveDepthGroup hP x r s
  have hfinQ : Finite Q := Finite.of_equiv _ (e.toEquiv.trans Multiplicative.toAdd)
  exact ⟨hN, fun a b => e.injective (by rw [map_mul, map_mul, mul_comm]), hfin, hfinQ,
    Nat.card_congr (e.toEquiv.trans Multiplicative.toAdd), φ, hφ, hker, ⟨e, fun _ => rfl⟩,
    HarishChandraSchwartz.characterPullbackEquiv φ hφ hker, fun _ _ => rfl⟩

/-! ### The lattices `𝔤_{x,r}` and the filtration data -/

section Lie

variable (hG : MoyPrasadModelStatement.{u}) (hZ : CentralizerModelStatement.{u})
  (hU : AffineRootGroupModelStatement.{u}) (hP : P.SatisfiesApartmentAxioms)

/-- Under `MoyPrasadLieSpanStatement`, `𝔤_{x,t}` is the lattice `lieFiltration x t` of the
filtration data of KP 13.3.3. -/
theorem positiveDepthLie_eq_lieFiltration (hSpan : MoyPrasadLieSpanStatement.{u})
    (x : P.Apartment) (t : ℝ≥0) :
    P.positiveDepthLie hG hP x t = (P.positiveDepthLieData hZ hU hP).lieFiltration x t :=
  hSpan F G P hG hZ hU minimalCongruentOrder hP (minimalCongruentCentralizerOrder F G P) x t

/-- Under `MoyPrasadLieSpanStatement`, `𝔤_{x,r+}` is `lieFiltrationPlus x r`. -/
theorem positiveDepthLiePlus_eq_lieFiltrationPlus (hSpan : MoyPrasadLieSpanStatement.{u})
    (x : P.Apartment) (r : ℝ≥0) :
    P.positiveDepthLiePlus hG hP x r = (P.positiveDepthLieData hZ hU hP).lieFiltrationPlus x r := by
  change (⨆ (s : ℝ≥0) (_ : r < s), P.positiveDepthLie hG hP x s) = _
  simp only [P.positiveDepthLie_eq_lieFiltration hG hZ hU hP hSpan x]
  rfl

include hZ hU in
/-- Under `MoyPrasadLieSpanStatement`, `t ↦ 𝔤_{x,t}` is decreasing, as `lieFiltration x` is. -/
theorem positiveDepthLie_antitone (hSpan : MoyPrasadLieSpanStatement.{u}) (x : P.Apartment) :
    Antitone (P.positiveDepthLie hG hP x) := by
  intro s t h
  rw [P.positiveDepthLie_eq_lieFiltration hG hZ hU hP hSpan,
    P.positiveDepthLie_eq_lieFiltration hG hZ hU hP hSpan]
  exact (P.positiveDepthLieData hZ hU hP).lieFiltration_antitone x h

include hZ hU in
/-- `𝔤_{x,r+}` already lies in one `𝔤_{x,s}` with `s > r`: it is a submodule of the finitely
generated `𝒪`-module `𝔤_{x,r}` over the noetherian ring `𝒪`, hence finitely generated, and
the family `𝔤_{x,s}` is directed. -/
theorem exists_positiveDepthLiePlus_le (hSpan : MoyPrasadLieSpanStatement.{u})
    (x : P.Apartment) (r : ℝ≥0) :
    ∃ s, r < s ∧ P.positiveDepthLiePlus hG hP x r ≤ P.positiveDepthLie hG hP x s := by
  have hanti := P.positiveDepthLie_antitone hG hZ hU hP hSpan x
  have hfg : (P.positiveDepthLie hG hP x r).FG :=
    (P.moyPrasadLie_isLattice hG hP (minimalCongruentCentralizerOrder F G P) x r).fg
  have hle : P.positiveDepthLiePlus hG hP x r ≤ P.positiveDepthLie hG hP x r :=
    iSup₂_le fun _ hs => hanti hs.le
  exact exists_le_of_fg_le_biSup_gt hanti (hfg.of_le hle) le_rfl

/-- `𝔤_{x,s} ≤ 𝔤_{x,r+}` for `r < s`. -/
theorem positiveDepthLie_le_positiveDepthLiePlus (x : P.Apartment) {r s : ℝ≥0} (hrs : r < s) :
    P.positiveDepthLie hG hP x s ≤ P.positiveDepthLiePlus hG hP x r :=
  P.moyPrasadLie_le_moyPrasadLiePlus hG hP (minimalCongruentCentralizerOrder F G P) x hrs

end Lie

/-- For `r > 0` there is `s > r` satisfying one of the alternatives of KP §13.5 with
`P_{x,r+} = P_{x,s}` and `𝔤_{x,r+} = 𝔤_{x,s}`. -/
theorem exists_positiveDepthPlus_eq (hG : MoyPrasadModelStatement.{u})
    (hZ : CentralizerModelStatement.{u}) (hU : AffineRootGroupModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (hSpan : MoyPrasadLieSpanStatement.{u}) (x : P.Apartment)
    (r : ℝ≥0) (hr : 0 < r) :
    ∃ s, r < s ∧ MoyPrasadAlternative F G r s ∧
      P.positiveDepthGroupPlus x r = P.positiveDepthGroup x s ∧
      P.positiveDepthLiePlus hG hP x r = P.positiveDepthLie hG hP x s := by
  obtain ⟨s₁, hs₁, hP₁⟩ := P.exists_positiveDepthGroupPlus_le hP x r
  obtain ⟨s₂, hs₂, hg₂⟩ := P.exists_positiveDepthLiePlus_le hG hZ hU hP hSpan x r
  have h2r : r < 2 * r := by
    rw [two_mul]
    exact lt_add_of_pos_right r hr
  refine ⟨min (min s₁ s₂) (min (2 * r) (r + 1)),
    lt_min (lt_min hs₁ hs₂) (lt_min h2r (lt_add_one r)), ?_, ?_, ?_⟩
  · have hs2 : min (min s₁ s₂) (min (2 * r) (r + 1)) ≤ 2 * r :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hs1 : min (min s₁ s₂) (min (2 * r) (r + 1)) ≤ r + 1 :=
      (min_le_right _ _).trans (min_le_right _ _)
    rcases le_or_gt r 1 with h1 | h1
    · refine Or.inr (Or.inr ⟨hs2, ?_⟩)
      rw [two_mul]
      exact add_le_add le_rfl h1
    · have hfl : ((⌊r⌋₊ : ℕ) : ℝ≥0) ≤ r := Nat.floor_le (by positivity)
      have hn : 0 < ⌊r⌋₊ := Nat.floor_pos.2 h1.le
      refine Or.inr (Or.inl ⟨r - ⌊r⌋₊, ⌊r⌋₊, ?_, hn, (tsub_add_cancel_of_le hfl).symm, ?_⟩)
      · rw [tsub_lt_iff_left hfl]
        exact Nat.lt_floor_add_one r
      · calc min (min s₁ s₂) (min (2 * r) (r + 1)) ≤ r + 1 := hs1
          _ ≤ r + ⌊r⌋₊ := add_le_add le_rfl (Nat.one_le_cast.2 hn)
          _ = r - ⌊r⌋₊ + 2 * ⌊r⌋₊ := by
            rw [two_mul, ← add_assoc, tsub_add_cancel_of_le hfl]
  · exact le_antisymm (hP₁.trans (P.positiveDepthGroup_antitone x
      ((min_le_left _ _).trans (min_le_left _ _))))
      (P.positiveDepthGroup_le_positiveDepthGroupPlus x
        (lt_min (lt_min hs₁ hs₂) (lt_min h2r (lt_add_one r))))
  · exact le_antisymm (hg₂.trans (P.positiveDepthLie_antitone hG hZ hU hP hSpan x
      ((min_le_left _ _).trans (min_le_right _ _))))
      (P.positiveDepthLie_le_positiveDepthLiePlus hG hP x
        (lt_min (lt_min hs₁ hs₂) (lt_min h2r (lt_add_one r))))

/-! ### Parts (b), (d): the graded pieces `P_{x,r}/P_{x,r+}` -/

/-- Parts (b) and (d) of `PositiveDepthConsumerStatement` at a fixed depth `r > 0`. -/
theorem positiveDepth_graded (hIso : MinimalCongruentMoyPrasadIsomorphismStatement.{u})
    (hSpan : MoyPrasadLieSpanStatement.{u}) (hLC : MoyPrasadLieLeftContinuityStatement.{u})
    (hG : MoyPrasadModelStatement.{u}) (hZ : CentralizerModelStatement.{u})
    (hU : AffineRootGroupModelStatement.{u}) (hP : P.SatisfiesApartmentAxioms) (x : P.Apartment)
    (hL : (P.positiveDepthLieData hZ hU hP).IsPeriodic) (r : ℝ≥0) (hr : 0 < r) :
    let L := P.positiveDepthLieData hZ hU hP
    let H := P.positiveDepthGroup x r
    let N := (P.positiveDepthGroupPlus x r).subgroupOf H
    let V := P.positiveDepthGradedLie hG hP x r
    let 𝔤r := (P.positiveDepthLie hG hP x r).toAddSubgroup
    ∃ hN : N.Normal, ∃ φ : H →* Multiplicative V,
      Function.Surjective φ ∧ φ.ker = N ∧
      (letI : N.Normal := hN
        ∃ e : H ⧸ N ≃* Multiplicative V, ∀ g : H, e (g : H ⧸ N) = φ g) ∧
      (∃ (n : ℕ) (E : V ≃+ (Fin n → 𝓀[F])), ∀ (a : 𝒪[F]) (X Y : 𝔤r),
        (Y : GenericLie 𝒪[F] G) = a • (X : GenericLie 𝒪[F] G) →
          E (QuotientAddGroup.mk Y) = IsLocalRing.residue 𝒪[F] a • E (QuotientAddGroup.mk X)) ∧
      (∀ X : GenericLie 𝒪[F] G,
        X ∈ P.positiveDepthLie hG hP x r ↔ X ∈ L.lieFiltrationReal x (-(-(r : ℝ)))) ∧
      ∃ κ : V ≃+ L.gradedLie x (-(-(r : ℝ))),
        (∀ (X : 𝔤r) (X' : L.lieFiltrationReal x (-(-(r : ℝ)))),
          (X : GenericLie 𝒪[F] G) = X' →
            κ (QuotientAddGroup.mk X) = Submodule.Quotient.mk X') ∧
        ∀ ψ : AddChar 𝓀[F] ℂ, ψ ≠ 1 →
          ∃ e : L.dualGradedLie x (-(r : ℝ)) ≃ HarishChandraSchwartz.characterAnnihilator N,
            ∀ (Y : L.dualLieFiltration x (-(r : ℝ))) (g : H),
              (((e (L.dualGradedLieProjection x (-(r : ℝ)) Y) : H →* ℂˣ) g : ℂˣ) : ℂ) =
                ψ (L.gradedLieDualPairing hL x (-(r : ℝ)) Y
                  (κ (Multiplicative.toAdd (φ g)))) := by
  intro L H N V 𝔤r
  -- `P_{x,r+} = P_{x,s}` and `𝔤_{x,r+} = 𝔤_{x,s}` for some `s > r` within KP's alternatives.
  obtain ⟨s, hrs, halt, hPs, hgs⟩ := P.exists_positiveDepthPlus_eq hG hZ hU hP hSpan x r hr
  obtain ⟨φ, hφ, hker⟩ : HasMoyPrasadQuotientIso H (P.positiveDepthGroupPlus x r)
      (P.positiveDepthLie hG hP x r).toAddSubgroup
      (P.positiveDepthLiePlus hG hP x r).toAddSubgroup := by
    rw [hPs, hgs]
    exact hIso F G P hG hP (minimalCongruentCentralizerOrder F G P) x r s hr hrs.le halt
  have hN : ((P.positiveDepthGroupPlus x r).subgroupOf H).Normal := hker ▸ φ.normal_ker
  -- `𝔤_{x,r}` and `𝔤_{x,r+}` are the lattices of the filtration data at `r = -(-r)`.
  have hS : ∀ t, P.positiveDepthLie hG hP x t = L.lieFiltration x t :=
    P.positiveDepthLie_eq_lieFiltration hG hZ hU hP hSpan x
  have hA : ∀ X, X ∈ P.positiveDepthLie hG hP x r ↔ X ∈ L.lieFiltrationReal x (-(-(r : ℝ))) := by
    intro X
    rw [neg_neg, L.lieFiltrationReal_coe, hS]
  have hB : ∀ X, X ∈ P.positiveDepthLiePlus hG hP x r ↔
      X ∈ L.lieFiltrationPlusReal x (-(-(r : ℝ))) := by
    intro X
    rw [neg_neg, L.lieFiltrationPlusReal_coe,
      P.positiveDepthLiePlus_eq_lieFiltrationPlus hG hZ hU hP hSpan]
  obtain ⟨κ, hκmk⟩ : ∃ κ : V ≃+ L.gradedLie x (-(-(r : ℝ))), ∀ X : 𝔤r,
      κ (QuotientAddGroup.mk X) = Submodule.Quotient.mk ⟨X.1, (hA X.1).1 X.2⟩ :=
    ⟨quotientTransportEquiv _ _ _ _ hA hB, quotientTransportEquiv_mk _ _ _ _ hA hB⟩
  have hκ : ∀ (X : 𝔤r) (X' : L.lieFiltrationReal x (-(-(r : ℝ)))),
      (X : GenericLie 𝒪[F] G) = X' → κ (QuotientAddGroup.mk X) = Submodule.Quotient.mk X' := by
    intro X X' h
    rw [hκmk X]
    exact congrArg _ (Subtype.ext h)
  -- The residue-field structure on the graded piece.
  have hlat : Submodule.IsLattice F (L.lieFiltrationReal x (-(-(r : ℝ)))) := by
    rw [neg_neg, L.lieFiltrationReal_coe, ← hS]
    exact P.moyPrasadLie_isLattice hG hP (minimalCongruentCentralizerOrder F G P) x r
  let _ : Module 𝓀[F] (L.gradedLie x (-(-(r : ℝ)))) := L.gradedLieResidueModule hL x _
  have : IsScalarTower 𝒪[F] 𝓀[F] (L.gradedLie x (-(-(r : ℝ)))) :=
    L.gradedLieResidue_isScalarTower hL x _
  have : Module.Finite 𝒪[F] (L.lieFiltrationReal x (-(-(r : ℝ)))) :=
    Module.Finite.iff_fg.2 hlat.fg
  have : Module.Finite 𝓀[F] (L.gradedLie x (-(-(r : ℝ)))) :=
    Module.Finite.of_restrictScalars_finite 𝒪[F] _ _
  let b := Module.finBasis 𝓀[F] (L.gradedLie x (-(-(r : ℝ))))
  refine ⟨hN, φ, hφ, hker, ⟨HarishChandraSchwartz.quotientMulEquivOfKer φ hφ hker, fun _ => rfl⟩,
    ⟨_, κ.trans b.equivFun.toAddEquiv, fun a X Y hXY => ?_⟩, hA, κ, hκ, fun ψ hψ => ?_⟩
  · rw [AddEquiv.trans_apply, AddEquiv.trans_apply]
    change b.equivFun (κ _) = IsLocalRing.residue 𝒪[F] a • b.equivFun (κ _)
    rw [← map_smul]
    congr 1
    rw [← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul, hκmk, hκmk,
      ← Submodule.Quotient.mk_smul]
    exact congrArg _ (Subtype.ext hXY)
  -- Left continuity of the filtration at `r` (needed for the duality of KP 13.3.4).
  have hc : L.IsLeftContinuousAt x (-(-(r : ℝ))) := by
    obtain ⟨s₀, hs₀, hsu⟩ :=
      hLC F G P hG hP (minimalCongruentCentralizerOrder F G P) x r hr
    rw [neg_neg]
    unfold LieFiltrationData.IsLeftContinuousAt
    refine ⟨s₀, NNReal.coe_lt_coe.2 hs₀, fun u hu hur => ?_⟩
    lift u to ℝ≥0 using s₀.2.trans hu.le
    rw [L.lieFiltrationReal_coe, L.lieFiltrationReal_coe, ← hS, ← hS]
    exact le_of_eq (hsu u (NNReal.coe_lt_coe.1 hu) (NNReal.coe_le_coe.1 hur))
  -- The dual description: `Y ↦ ψ ∘ ⟨Y, -⟩ ∘ κ ∘ φ`.
  let Λ := L.dualGradedLieLinearEquiv hL x (-(r : ℝ)) hc
  let T := HarishChandraSchwartz.characterPullbackEquiv φ hφ hker
  have hsurj : Function.Surjective (algebraMap 𝒪[F] 𝓀[F]) := by
    rw [IsLocalRing.ResidueField.algebraMap_eq]
    exact IsLocalRing.residue_surjective
  let f : L.dualGradedLie x (-(r : ℝ)) → HarishChandraSchwartz.characterAnnihilator N :=
    fun Y => T ((ψ.compAddMonoidHom (Λ Y : L.gradedLie x (-(-(r : ℝ))) →+ 𝓀[F])).compAddMonoidHom
      κ.toAddMonoidHom)
  have hf : Function.Bijective f :=
    T.bijective.comp ((HarishChandraSchwartz.bijective_compAddMonoidHom_addEquiv κ).comp
      ((HarishChandraSchwartz.bijective_compAddMonoidHom_linearMap hsurj ψ hψ).comp
        Λ.bijective))
  refine ⟨Equiv.ofBijective f hf, fun Y g => ?_⟩
  exact congrArg ψ (LinearMap.congr_fun (L.dualGradedLieLinearEquiv_projection hL x _ hc Y) _)

end ParahoricBuildingData

/-! ### The reduction -/

/-- **Reduction of the positive-depth consumer.** KP Theorem 13.5.1 (1), the description of
`𝔤_{x,r}` in KP 13.3.3, the periodicity of KP 13.3.1 and the left continuity of `r ↦ 𝔤_{x,r}`
imply `PositiveDepthConsumerStatement`. -/
theorem positiveDepthConsumerReduction : PositiveDepthConsumerReductionStatement.{u} := by
  intro hIso hSpan hPer hLC F _ _ _ _ G _ hG hZ hU P hP x
  refine ⟨fun r s hr hrs halt => P.positiveDepth_quotient hIso hG hP x r s hr hrs halt, ?_⟩
  have hL : (P.positiveDepthLieData hZ hU hP).IsPeriodic :=
    (hPer F G P hG hZ hU minimalCongruentOrder hP (minimalCongruentCentralizerOrder F G P)).2
  exact ⟨hL, fun r hr => P.positiveDepth_graded hIso hSpan hLC hG hZ hU hP x hL r hr⟩

end Langlands.Geometry.Building
