import Langlands.Covering.KazhdanPatterson.KPBlockCaseEndomorphism
import Langlands.Covering.KazhdanPatterson.KPLeviGeometricLemmaProof

/-! # Reduction of endomorphisms of torus induction to a standard Levi

Let `τ` be a smooth representation of the covered torus whose power-section character `χ` has
Weyl stabilizer contained in `W_L`. If the endomorphisms of `i^L_∅ τ` have rank at most one, then
so do the endomorphisms of `i^G_∅ τ`. The proof applies the geometric lemma twice: first to
`r^G_L i^G_∅ τ`, then to `r^L_∅ i^L_∅ (ᵍτ)` for each graded piece, and compares power-section
characters. -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

section Minimal

variable {r : ℕ}

/-- A minimal representative that preserves the blocks of `L` is the identity. -/
theorem eq_one_of_isMinimalRepresentative_of_mem_blockWeyl {I L : Finset (Fin (r - 1))}
    {w : Equiv.Perm (Fin r)}
    (hw : Geometric.IsMinimalRepresentative (kpRootShape r I) (kpRootShape r L) w)
    (hwL : w ∈ Geometric.blockWeyl (kpRootShape r L)) : w = 1 := by
  have hinv : ∀ b, w⁻¹ (w b) = b := fun b => Equiv.Perm.inv_eq_iff_eq.mpr rfl
  have key : ∀ a, w⁻¹ a = a := fun a₀ =>
    WellFoundedLT.induction (motive := fun a => w⁻¹ a = a) a₀ (fun a ih => by
      have hb : kpBlock L (w a) = kpBlock L a := hwL a
      rcases lt_trichotomy (w a) a with h | h | h
      · have h1 := ih (w a) h
        rw [hinv] at h1
        rw [← h1] at h
        exact (lt_irrefl _ h).elim
      · rw [Equiv.Perm.inv_eq_iff_eq]
        exact h.symm
      · have hlt := IsMinimalRepresentative.inv_lt_of_lt hw hb.symm h
        rw [hinv] at hlt
        have h1 := w⁻¹.injective (ih (w⁻¹ a) hlt)
        rw [h1] at hlt
        exact (lt_irrefl _ hlt).elim)
  have h1 : w⁻¹ = 1 := Equiv.ext key
  exact inv_eq_one.mp h1

end Minimal

section Scalars

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- An element acting by different scalars on two representations admits no nonzero
intertwiner. -/
theorem intertwiningMap_eq_zero_of_scalar_ne (ρ : Representation k G V)
    (π : Representation k G W) (g : G) (a b : k) (hρ : ∀ v, ρ g v = a • v)
    (hπ : ∀ w, π g w = b • w) (hab : a ≠ b) (f : ρ.IntertwiningMap π) : f = 0 := by
  ext v
  have h := f.isIntertwining (g := g) (v := v)
  rw [hρ, hπ, map_smul] at h
  have h2 : (a - b) • f v = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hab)

end Scalars

section Cover

open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear (permutation)

universe u

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- If the covered Levi of `J` lies in the covered torus, then `J` is empty. -/
theorem eq_empty_of_kpStandardLevi_le_empty {J : Finset (Fin (r - 1))}
    (h : ∀ x : σ.Extension, x ∈ kpStandardLevi σ J → x ∈ kpStandardLevi σ ∅) : J = ∅ := by
  by_contra hne
  obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hy : sectionMap σ (GeneralLinear.transvectionUnit (rootLow t) (rootHigh t)
      (rootLow_lt_rootHigh t).ne 1) ∈ kpStandardLevi σ J := by
    apply kpStandardLevi_mono σ (Finset.singleton_subset_iff.mpr ht)
    rw [mem_kpStandardLevi, NormalizedTwoCocycle.Extension.projection_sectionMap]
    exact transvectionUnit_mem_kpLevi_singleton t 1
  have h0 := h _ hy
  rw [mem_kpStandardLevi, NormalizedTwoCocycle.Extension.projection_sectionMap,
    mem_kpLevi_iff] at h0
  have h1 := h0 (rootLow t) (rootHigh t)
    (fun h' => (rootLow_lt_rootHigh t).ne (kpBlock_empty_injective h'))
  simp [GeneralLinear.transvectionUnit, Matrix.transvection,
    (rootLow_lt_rootHigh t).ne] at h1

/-- Conjugation by a lift of a permutation matrix preserves the covered torus. -/
theorem mem_kpStandardLevi_empty_of_conj {g x : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = permutation r F w) (h : g⁻¹ * x * g ∈ kpStandardLevi σ ∅) :
    x ∈ kpStandardLevi σ ∅ := by
  rw [mem_kpStandardLevi, map_mul, map_mul, map_inv, hg, mem_kpLevi_iff] at h
  rw [mem_kpStandardLevi, mem_kpLevi_iff]
  intro a b hab
  have hab' : kpBlock (r := r) ∅ (w⁻¹ a) ≠ kpBlock ∅ (w⁻¹ b) := by
    intro h'
    apply hab
    rw [w⁻¹.injective (kpBlock_empty_injective h')]
  have h1 := h (w⁻¹ a) (w⁻¹ b) hab'
  rw [permutation_inv_conj_entry] at h1
  simpa using h1

end Cover

section Isos

open NormalizedTwoCocycle.Extension (inl projection sectionMap)

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (D : LocalSplitData (projection σ))

/-- Normalized induction from a covered standard Levi to itself is the identity. -/
def kpLeviInductionSelfIso {I : Finset (Fin (r - 1))} (h : I ⊆ I)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) :
    letI : TopologicalSpace σ.Extension := D.topology
    (kpLeviInduction.{u, u} σ D hn h).obj ρ ≅ ρ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  exact Aubert.General.leviFullInductionIso (kpStandardLevi_isClosed σ D hn I)
      (kpStandardLevi_mono σ h) (kpStandard_isSemidirectDecomposition_of_subset σ D hn h)
      (kpStandardUnipotent_isClosed σ D hn I) rfl ρ ≪≫
    Aubert.General.conjugationFunctorOneIso _ ρ

/-- The normalized Jacquet functor from a covered standard Levi to itself is the identity. -/
def kpLeviJacquetSelfIso {I : Finset (Fin (r - 1))} (h : I ⊆ I)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) :
    letI : TopologicalSpace σ.Extension := D.topology
    (kpLeviJacquet.{u, u} σ D hn h).obj ρ ≅ ρ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  exact Aubert.General.leviFullJacquetIso (kpStandardLevi_isClosed σ D hn I)
      (kpStandardLevi_mono σ h) (kpStandard_isSemidirectDecomposition_of_subset σ D hn h)
      (kpStandardUnipotent_isClosed σ D hn I) rfl ρ ≪≫
    Aubert.General.conjugationFunctorOneIso _ ρ

/-- Conjugation by a central element is isomorphic to the identity. -/
def conjugationFunctorCentralIso {I : Finset (Fin (r - 1))} (g : σ.Extension)
    (hgc : g ∈ Subgroup.center σ.Extension)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) :
    letI : TopologicalSpace σ.Extension := D.topology
    (Aubert.General.conjugationFunctor g hg).obj ρ ≅ ρ := by
  let : TopologicalSpace σ.Extension := D.topology
  exact SmoothRep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℂ ρ) fun x => by
    have hx : Aubert.General.conjugationEquiv g hg x = x := Subtype.ext (by
      change g⁻¹ * (x : σ.Extension) * g = x
      rw [mul_assoc, Subgroup.mem_center_iff.mp hgc (x : σ.Extension), ← mul_assoc,
        inv_mul_cancel, one_mul])
    ext v
    change ρ.representation (Aubert.General.conjugationEquiv g hg x) v = ρ.representation x v
    rw [hx])

end Isos

section Reduction

open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear (permutation)

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (D : LocalSplitData (projection σ))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

include hA hσ in
/-- On the conjugate of a torus representation by a lift of `w`, the power section
`s(diag(d^n))` acts as `s(diag((d ∘ w)^n))` does on the original. -/
theorem conjugationFunctor_sectionMap_pow_apply {B : Finset (Fin (r - 1))}
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ ∅))
    (g : σ.Extension)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ B ↔ g⁻¹ * x * g ∈ kpStandardLevi σ ∅)
    {w : Equiv.Perm (Fin r)} (hgw : projection σ g = permutation r F w) (d : Fin r → Fˣ) :
    letI : TopologicalSpace σ.Extension := D.topology
    ((Aubert.General.conjugationFunctor g hg).obj τ).representation
        ⟨sectionMap σ (diagonalUnits (d ^ n)), sectionMap_diagonalUnits_mem_kpStandardLevi σ B _⟩ =
      τ.representation ⟨sectionMap σ (diagonalUnits ((d ∘ w) ^ n)),
        sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ := by
  let : TopologicalSpace σ.Extension := D.topology
  change τ.representation (Aubert.General.conjugationEquiv g hg _) = _
  congr 1
  apply Subtype.ext
  exact conj_sectionMap_diagonalUnits_pow σ H c hA hσ hgw d

include hA hσ in
/-- If no `W_L`-translate of the power-section character of `ρ` equals that of `τ`, there are no
nonzero intertwiners `i^L_∅ ρ → i^L_∅ τ`. -/
theorem kpLeviInduction_rank_hom_eq_zero (L : Finset (Fin (r - 1)))
    (ρ τ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ ∅))
    (χ₁ χ₂ : (Fin r → Fˣ) →* ℂˣ)
    (hρ : letI : TopologicalSpace σ.Extension := D.topology
      ∀ d : Fin r → Fˣ, ρ.representation ⟨sectionMap σ (diagonalUnits (d ^ n)),
        sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ = (χ₁ d : ℂ) • LinearMap.id)
    (hτ : letI : TopologicalSpace σ.Extension := D.topology
      ∀ d : Fin r → Fˣ, τ.representation ⟨sectionMap σ (diagonalUnits (d ^ n)),
        sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ = (χ₂ d : ℂ) • LinearMap.id)
    (hne : ∀ v ∈ Geometric.blockWeyl (kpRootShape r L), ∃ d : Fin r → Fˣ, χ₁ (d ∘ v) ≠ χ₂ d) :
    letI : TopologicalSpace σ.Extension := D.topology
    Module.rank ℂ (((kpLeviInduction.{u, u} σ D hn (Finset.empty_subset L)).obj
        ρ).representation.IntertwiningMap
      ((kpLeviInduction.{u, u} σ D hn (Finset.empty_subset L)).obj τ).representation) = 0 := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  rw [(kpLeviInductionHomEquiv σ D hn (Finset.empty_subset L) _ τ).rank_eq]
  obtain ⟨m, s, e, hgr⟩ := kpLeviGeometricLemma F r n σ D hn ∅ ∅ L (Finset.empty_subset L)
    (Finset.empty_subset L) ρ
  refine le_antisymm ?_ zero_le
  have hle := ObjectRepFiltration.rank_intertwiningMap_le_sum s τ.representation (fun _ => 0) ?_
  · simpa using hle
  intro j
  obtain ⟨Iw, Jw, hIw, hJw, g, -, hgw, -, hg, ⟨φ⟩⟩ := hgr j
  obtain rfl := Finset.subset_empty.mp hIw
  obtain rfl := Finset.subset_empty.mp hJw
  let ψ : s.smoothGradedObject j ≅ (Aubert.General.conjugationFunctor g hg).obj ρ :=
    φ ≪≫ kpLeviInductionSelfIso σ hn D hJw _ ≪≫
      (Aubert.General.conjugationFunctor g hg).mapIso (kpLeviJacquetSelfIso σ hn D hIw ρ)
  change Module.rank ℂ ((s.smoothGradedObject j).representation.IntertwiningMap
    τ.representation) ≤ _
  rw [(CentralCharacterSplitting.intertwiningMapCongrLeft (π := τ.representation)
    (SmoothRep.equivOfIso ψ)).rank_eq]
  obtain ⟨d, hd⟩ := hne (e j).val (e j).2.2
  have hz : Module.rank ℂ (((Aubert.General.conjugationFunctor g hg).obj
      ρ).representation.IntertwiningMap τ.representation) = 0 := by
    refine rank_zero_iff_forall_zero.mpr fun f => ?_
    refine intertwiningMap_eq_zero_of_scalar_ne _ _
      ⟨sectionMap σ (diagonalUnits (d ^ n)), sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩
      ((χ₁ (d ∘ (e j).val) : ℂˣ) : ℂ) ((χ₂ d : ℂˣ) : ℂ) (fun v => ?_) (fun v => ?_)
      (fun h => hd (Units.ext h)) f
    · rw [conjugationFunctor_sectionMap_pow_apply σ D H c hA hσ ρ g hg hgw d, hρ]
      rfl
    · rw [hτ]
      rfl
  rw [hz]
  simp

include hA hσ in
/-- **Levi reduction.** Let `τ` be a smooth representation of the covered torus on which
`s(diag(d^n))` acts by `χ(d)`. If every permutation fixing `χ` preserves the blocks of `L`, the
endomorphisms of `i^G_∅ τ` (`G` the covered standard Levi with all simple roots) have rank at
most one as soon as those of `i^L_∅ τ` do. -/
theorem kpLeviReduction_rank_le_one (L : Finset (Fin (r - 1)))
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ ∅))
    (χ : (Fin r → Fˣ) →* ℂˣ)
    (hχ : letI : TopologicalSpace σ.Extension := D.topology
      ∀ d : Fin r → Fˣ, τ.representation ⟨sectionMap σ (diagonalUnits (d ^ n)),
        sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ = (χ d : ℂ) • LinearMap.id)
    (hstab : ∀ w : Equiv.Perm (Fin r), (∀ d : Fin r → Fˣ, χ (d ∘ w) = χ d) →
      w ∈ Geometric.blockWeyl (kpRootShape r L))
    (hL : letI : TopologicalSpace σ.Extension := D.topology
      Module.rank ℂ (((kpLeviInduction.{u, u} σ D hn (Finset.empty_subset L)).obj
          τ).representation.IntertwiningMap
        ((kpLeviInduction.{u, u} σ D hn (Finset.empty_subset L)).obj τ).representation) ≤ 1) :
    letI : TopologicalSpace σ.Extension := D.topology
    Module.rank ℂ (((kpLeviInduction.{u, u} σ D hn (Finset.empty_subset Finset.univ)).obj
        τ).representation.IntertwiningMap
      ((kpLeviInduction.{u, u} σ D hn (Finset.empty_subset Finset.univ)).obj
        τ).representation) ≤ 1 := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have hLU : L ⊆ Finset.univ := Finset.subset_univ L
  let X := (kpLeviInduction.{u, u} σ D hn (Finset.empty_subset Finset.univ)).obj τ
  let S := (kpLeviInduction.{u, u} σ D hn (Finset.empty_subset L)).obj τ
  let A := (kpLeviJacquet.{u, u} σ D hn hLU).obj X
  obtain ⟨st⟩ := (kpLeviParabolicStages F r n σ D hn).2 ∅ L Finset.univ
    (Finset.empty_subset _) hLU
  have hrankX : Module.rank ℂ (X.representation.IntertwiningMap X.representation) =
      Module.rank ℂ (A.representation.IntertwiningMap S.representation) := by
    rw [(intertwiningMapCongrRight X.representation
      (SmoothRep.equivOfIso (st.app τ).symm)).rank_eq]
    exact (kpLeviInductionHomEquiv σ D hn hLU X S).rank_eq
  change Module.rank ℂ (X.representation.IntertwiningMap X.representation) ≤ 1
  rw [hrankX]
  obtain ⟨m, s, e, hgr⟩ := kpLeviGeometricLemma F r n σ D hn ∅ L Finset.univ
    (Finset.empty_subset _) hLU τ
  have hle := ObjectRepFiltration.rank_intertwiningMap_le_sum s S.representation
    (fun j => if (e j).val = 1 then 1 else 0) ?_
  · refine hle.trans ?_
    have hcard : (∑ j, if (e j).val = 1 then 1 else 0 : ℕ) ≤ 1 := by
      rw [Finset.sum_boole]
      refine Finset.card_le_one.mpr fun a ha b hb => e.injective (Subtype.ext ?_)
      exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    exact_mod_cast hcard
  intro j
  obtain ⟨Iw, Jw, hIw, hJw, g, -, hgw, -, hg, ⟨φ⟩⟩ := hgr j
  obtain rfl := Finset.subset_empty.mp hIw
  have hJw0 : Jw = ∅ := eq_empty_of_kpStandardLevi_le_empty σ fun x hx =>
    mem_kpStandardLevi_empty_of_conj σ hgw ((hg x).mp hx)
  subst hJw0
  let ψ : s.smoothGradedObject j ≅
      (kpLeviInduction.{u, u} σ D hn hJw).obj ((Aubert.General.conjugationFunctor g hg).obj τ) :=
    φ ≪≫ (kpLeviInduction.{u, u} σ D hn hJw).mapIso
      ((Aubert.General.conjugationFunctor g hg).mapIso (kpLeviJacquetSelfIso σ hn D hIw τ))
  change Module.rank ℂ ((s.smoothGradedObject j).representation.IntertwiningMap
    S.representation) ≤ _
  rw [(CentralCharacterSplitting.intertwiningMapCongrLeft (π := S.representation)
    (SmoothRep.equivOfIso ψ)).rank_eq]
  by_cases hu : (e j).val = 1
  · have hgc : g ∈ Subgroup.center σ.Extension := σ.ker_projection_le_center (by
      rw [MonoidHom.mem_ker, hgw, hu, map_one])
    let θ := (kpLeviInduction.{u, u} σ D hn hJw).mapIso
      (conjugationFunctorCentralIso σ D g hgc hg τ)
    rw [(CentralCharacterSplitting.intertwiningMapCongrLeft (π := S.representation)
      (SmoothRep.equivOfIso θ)).rank_eq]
    simpa [hu] using hL
  · have hz := kpLeviInduction_rank_hom_eq_zero σ hn D H c hA hσ L
      ((Aubert.General.conjugationFunctor g hg).obj τ) τ (χ.comp (permuteCoordinates (e j).val))
      χ (fun d => by
        ext v
        rw [conjugationFunctor_sectionMap_pow_apply σ D H c hA hσ τ g hg hgw d, hχ]
        rfl) hχ (fun v hv => by
        by_contra hall
        push Not at hall
        have hvu : v * (e j).val ∈ Geometric.blockWeyl (kpRootShape r L) :=
          hstab _ fun d => by simpa [Function.comp_assoc] using hall d
        have hu' : (e j).val ∈ Geometric.blockWeyl (kpRootShape r L) := by
          simpa using (Geometric.blockWeyl (kpRootShape r L)).mul_mem
            ((Geometric.blockWeyl (kpRootShape r L)).inv_mem hv) hvu
        exact hu (eq_one_of_isMinimalRepresentative_of_mem_blockWeyl (e j).2.1 hu'))
    rw [hz]
    simp [hu]

end Reduction

end Langlands.KazhdanPatterson

end
