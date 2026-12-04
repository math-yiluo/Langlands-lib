import Langlands.BaseChange.OpenSubgroupCliffordCharacter
import Langlands.BaseChange.DeterminantPreimageCharacterLocalIntegrabilityStatement
import Langlands.BaseChange.KappaTwistedCharacterLocalIntegrabilityStatement
import Langlands.Representation.Hecke.CommonInvarianceProof
import Langlands.Group.GL.UpperBruhatCells

/-!
# `κ`-twisted local integrability from characters of `det⁻¹(N)`

For a nonarchimedean local field `F` of characteristic zero, the local integrability of the
characters of the open subgroups `det⁻¹(N)` of `GL_n(F)`
(`DeterminantPreimageCharacterLocalIntegrabilityStatement`) implies the local integrability of
`κ`-twisted characters of `GL_n(F)` (`KappaTwistedCharacterLocalIntegrabilityStatement`):
`KappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimageStatement` states the implication
and `kappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimage` proves it, following
Henniart–Lemaire 2010, 2.7.

For `n ≥ 1`, Schur's lemma for the central scalar matrices gives `κ^n = 1`; `κ ∘ det` is trivial
on an open subgroup fixing a vector `v` and `A v ≠ 0`, so `ker κ` is open (through the continuous
section `t ↦ diag(t, 1, …, 1)` of the determinant) and of finite index. With
`G⁰ = det⁻¹(ker κ)`, Schur's lemma makes `A^n` a nonzero scalar, and after rescaling `A^n = 1`;
Clifford theory for the open subgroup `G⁰`
(`exists_isTwistedCharacterFunction_of_openSubgroup`) gives the twisted character function. For
`n = 0` the determinant is trivial and the same argument runs with `N = F^×` and `e = 1`. See the
paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u uG uV

section Normalize

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Schur normalization: if `ρ(g) ∘ A = c(g) · (A ∘ ρ(g))` with `c(g)^e = 1` and `A ≠ 0`, then
`A = a • B` with `a ≠ 0` and `B^e = 1`. -/
theorem exists_smul_pow_eq_one_of_twist (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (hirr : ρ.IsIrreducible) (A : Module.End ℂ V) (hA : A ≠ 0) (c : G → ℂ)
    (hc : ∀ g, ρ g ∘ₗ A = c g • (A ∘ₗ ρ g)) (e : ℕ) (he : 0 < e) (hce : ∀ g, c g ^ e = 1) :
    ∃ a : ℂ, a ≠ 0 ∧ (a⁻¹ • A) ^ e = 1 := by
  have hc0 : ∀ g, c g ≠ 0 := fun g h0 => by
    have := hce g
    rw [h0, zero_pow he.ne'] at this
    exact zero_ne_one this
  have hG : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K := by
    intro K
    obtain ⟨L, hLK, hLc, -⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ K
    exact ⟨L, hLc, hLK⟩
  -- `A^e` commutes with `ρ`
  have hcv : ∀ g v, ρ g (A v) = c g • A (ρ g v) := fun g v => LinearMap.congr_fun (hc g) v
  have hpow : ∀ (j : ℕ) (g : G) (v : V), ρ g ((A ^ j) v) = c g ^ j • (A ^ j) (ρ g v) := by
    intro j g v
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, hcv, ih, map_smul, smul_smul, Module.End.mul_apply,
        pow_succ']
  let T : ρ.IntertwiningMap ρ :=
    { toLinearMap := A ^ e
      isIntertwining' := fun g => by
        ext v
        change (A ^ e) (ρ g v) = ρ g ((A ^ e) v)
        rw [hpow, hce, one_smul] }
  obtain ⟨b, hb⟩ := exists_eq_smul_of_isAdmissible hG hρ hirr T
  have hAe : A ^ e = b • 1 := LinearMap.ext fun v => hb v
  -- `b ≠ 0`: otherwise `ker A` is a nonzero subrepresentation
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hAe
    obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
      by_contra h
      push Not at h
      exact hA (LinearMap.ext h)
    let K : Subrepresentation ρ :=
      { toSubmodule := LinearMap.ker A
        apply_mem_toSubmodule := fun g w hw => by
          rw [LinearMap.mem_ker] at hw ⊢
          have h1 := apply_eigen_of_twist hc (hc0 g) (z := 0) (w := w) (by rw [hw, zero_smul])
          rw [h1, mul_zero, zero_smul] }
    rcases hirr.eq_bot_or_eq_top K with hK | hK
    · have hinj : Function.Injective A :=
        LinearMap.ker_eq_bot.1 (congrArg Subrepresentation.toSubmodule hK)
      have hinj' : Function.Injective ⇑(A ^ e) := by
        rw [Module.End.coe_pow]
        exact hinj.iterate e
      have hv0 : v = 0 := hinj' (by rw [hAe]; simp)
      exact hv (by rw [hv0, map_zero])
    · apply hv
      have hvK : v ∈ K.toSubmodule := by rw [hK]; trivial
      exact hvK
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq b he
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow he.ne'] at ha
    exact hb0 ha.symm
  refine ⟨a, ha0, ?_⟩
  rw [smul_pow, hAe, smul_smul, inv_pow, ha, inv_mul_cancel₀ hb0, one_smul]

end Normalize

/-- Local integrability of the characters of the subgroups `det⁻¹(N)` of `GL_n(F)` implies local
integrability of `κ`-twisted characters of `GL_n(F)` (Henniart–Lemaire 2010, 2.7). -/
def KappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimageStatement : Prop :=
  DeterminantPreimageCharacterLocalIntegrabilityStatement.{u, uV} →
    KappaTwistedCharacterLocalIntegrabilityStatement.{u, uV}

/-- Proof of `KappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimageStatement`: normalize
`A` so that `A^e = 1`, where `e = n` (or `e = 1` when `n = 0`), and apply Clifford theory for
the open subgroup `det⁻¹(N)` with `N = ker κ` (or `N = F^×` when `n = 0`). -/
theorem kappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimage :
    KappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimageStatement.{u, uV} := by
  intro hS2 F _ _ _ _ _ n κ
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  intro V _ _ π hπ hirr A hA
  let c : GeneralLinear n F → ℂ := fun g => (κ (GeneralLinear.determinant g) : ℂ)
  have core : ∀ (N : Subgroup Fˣ) (hNo : IsOpen (N : Set Fˣ)), N.FiniteIndex → ∀ e : ℕ, 0 < e →
      (∀ g, c g ^ e = 1) → (∀ g, c g = 1 ↔ g ∈ N.comap GeneralLinear.determinant) →
      ∃ Θ : GeneralLinear n F → ℂ, IsTwistedCharacterFunction π hπ A Θ ∧
        ∀ g, IsRegularSemisimple g → ∀ᶠ x in nhds g, Θ x = Θ g := by
    intro N hNo hNf e he hce hcN
    have hH : IsOpen ((N.comap GeneralLinear.determinant : Subgroup (GeneralLinear n F)) :
        Set (GeneralLinear n F)) :=
      hNo.preimage (GeneralLinear.determinantContinuous (n := n) (R := F)).continuous
    have : LocallyCompactSpace (N.comap (GeneralLinear.determinant (n := n) (R := F))) :=
      hH.locallyCompactSpace
    obtain ⟨a, ha0, hB⟩ := exists_smul_pow_eq_one_of_twist π hπ hirr A hA.1 c hA.2 e he hce
    have hcB : ∀ g, π g ∘ₗ (a⁻¹ • A) = c g • ((a⁻¹ • A) ∘ₗ π g) := fun g => by
      rw [LinearMap.comp_smul, hA.2 g, LinearMap.smul_comp, smul_comm]
    obtain ⟨Θ, hΘ, hloc⟩ := exists_isTwistedCharacterFunction_of_openSubgroup
      (N.comap GeneralLinear.determinant) hH (fun g => IsRegularSemisimple g)
      (fun σ hσ hirrσ => hS2 F n N hNo hNf σ hσ hirrσ)
      π hπ hirr (a⁻¹ • A) c hcB e he hce hcN hB
    refine ⟨fun x => a * Θ x, ?_, fun g hg => ?_⟩
    · have := hΘ.smul a
      rwa [smul_smul, mul_inv_cancel₀ ha0, one_smul] at this
    · filter_upwards [hloc g hg] with x hx
      rw [hx]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- rank zero: the determinant is trivial
    subst hn
    have hdet : ∀ g : GeneralLinear 0 F, GeneralLinear.determinant g = 1 := fun g =>
      Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply])
    refine core ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ) inferInstance 1 one_pos
      (fun g => ?_) (fun g => ?_)
    · simp [c, hdet g]
    · simp [c, hdet g]
  · -- positive rank
    have hG : ∀ K : OpenSubgroup (GeneralLinear n F), ∃ L : OpenSubgroup (GeneralLinear n F),
        IsCompact (L : Set (GeneralLinear n F)) ∧ L ≤ K := by
      intro K
      obtain ⟨L, hLK, hLc, -⟩ :=
        Hecke.TestFunction.commonCompactOpenBiInvariance (GeneralLinear n F) ∅ K
      exact ⟨L, hLc, hLK⟩
    obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
      by_contra h
      push Not at h
      exact hA.1 (LinearMap.ext h)
    have hcv : ∀ g w, π g (A w) = c g • A (π g w) := fun g w => LinearMap.congr_fun (hA.2 g) w
    -- `κ^n = 1`, from Schur's lemma for the central scalar matrices
    have hκn : ∀ t : Fˣ, (κ t : ℂ) ^ n = 1 := by
      intro t
      let s := GeneralLinear.scalar (n := n) t
      let T : π.IntertwiningMap π :=
        { toLinearMap := π s
          isIntertwining' := fun g => by
            rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul]
            exact congrArg π (Matrix.GeneralLinearGroup.scalar_commute t g) }
      obtain ⟨σ, hσ⟩ := exists_eq_smul_of_isAdmissible hG hπ hirr T
      have hσ0 : σ ≠ 0 := by
        rintro rfl
        apply hv
        have h1 : π s (π s⁻¹ (A v)) = A v := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
        rw [← h1]
        exact (hσ _).trans (zero_smul _ _)
      have h2 := hcv s v
      have h3 : π s v = σ • v := hσ v
      have h4 : π s (A v) = σ • A v := hσ (A v)
      rw [h4, h3, map_smul, smul_smul] at h2
      have h5 : (σ - c s * σ) • A v = 0 := by rw [sub_smul, h2, sub_self]
      rcases smul_eq_zero.1 h5 with h6 | h6
      · have h7 : c s = 1 := by
          have : σ * (1 - c s) = 0 := by rw [mul_sub, mul_one, mul_comm]; exact h6
          rcases mul_eq_zero.1 this with h8 | h8
          · exact absurd h8 hσ0
          · exact (sub_eq_zero.1 h8).symm
        simpa [c, s, Matrix.GeneralLinearGroup.det_scalar] using h7
      · exact absurd h6 hv
    -- the kernel of `κ` is open: `κ ∘ det` is trivial on an open subgroup
    obtain ⟨U₁, hU₁⟩ := hπ.1 v
    obtain ⟨U₂, hU₂⟩ := hπ.1 (A v)
    have hcK : ∀ k ∈ U₁ ⊓ U₂, c k = 1 := by
      intro k hk
      have h1 : π k v = v := hU₁ ⟨k, (inf_le_left : U₁ ⊓ U₂ ≤ U₁) hk⟩
      have h2 : π k (A v) = A v := hU₂ ⟨k, (inf_le_right : U₁ ⊓ U₂ ≤ U₂) hk⟩
      have h := hcv k v
      rw [h1, h2] at h
      have h0 : (c k - 1) • A v = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
      rcases smul_eq_zero.1 h0 with h' | h'
      · exact sub_eq_zero.1 h'
      · exact absurd h' hv
    classical
    let d : Fˣ →* GeneralLinear n F :=
      (GeneralLinear.Iwasawa.diagonalUnits (m := n) (F := F)).comp
        (MonoidHom.mulSingle (fun _ : Fin n => Fˣ) ⟨0, hn⟩)
    have hd : Continuous d :=
      (GeneralLinear.continuous_diagonalUnits n).comp
        (continuous_mulSingle (A := fun _ : Fin n => Fˣ) (⟨0, hn⟩ : Fin n))
    have hdet : ∀ t, GeneralLinear.determinant (d t) = t := by
      intro t
      apply Units.ext
      simp [d, GeneralLinear.Iwasawa.diagonalUnits, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.det_diagonal]
      rw [← Units.coe_prod, Fintype.prod_pi_mulSingle']
    have hNo : IsOpen (κ.ker : Set Fˣ) := by
      apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
      have hU : ((U₁ ⊓ U₂ : OpenSubgroup (GeneralLinear n F)) : Set (GeneralLinear n F)) ∈
          nhds (d 1) := by
        rw [map_one]
        exact (U₁ ⊓ U₂).isOpen.mem_nhds (U₁ ⊓ U₂).one_mem
      filter_upwards [hd.continuousAt.preimage_mem_nhds hU] with t ht
      have := hcK (d t) ht
      simp only [c, hdet t, Circle.coe_eq_one] at this
      exact this
    have hfin : Finite κ.range := by
      let f : κ.range → (Polynomial.nthRoots n (1 : ℂ)).toFinset := fun z =>
        ⟨((z : Circle) : ℂ), by
          obtain ⟨t, ht⟩ := z.2
          rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn, ← ht]
          exact hκn t⟩
      refine Finite.of_injective f fun z w h => ?_
      have h' := congrArg (fun x : (Polynomial.nthRoots n (1 : ℂ)).toFinset => (x : ℂ)) h
      exact Subtype.ext (Circle.coe_injective h')
    refine core κ.ker hNo (Subgroup.finiteIndex_ker κ) n hn (fun g => hκn _) (fun g => ?_)
    simp [c, Circle.coe_eq_one]

end Langlands.BaseChange
