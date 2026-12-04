import Langlands.Covering.KazhdanPatterson.MatsumotoSet
import Mathlib.GroupTheory.Perm.Sign

/-!
# Matsumoto's central extension of `GL_n`

The right operations `lamS`, `muS`, `etaS` on Matsumoto's set generate a group acting
transitively, and act on the matrix coordinate by right multiplication. The group
`MSet.ext c m` of all permutations commuting with them contains the left operations `lam`,
`mu`, `eta`. As in Milnor, *Introduction to Algebraic K-Theory*, §12 (Lemma 12.8 and
Theorem 12.9, printed pp. 117–120), adapted to this centralizer and to the reflection
representatives of `MatsumotoSet`, an element `g` of `MSet.ext c m` acts on the matrix
coordinate by left multiplication by a matrix `Ψ g`; `Ψ` is a homomorphism to `GL_{m+1}(F)`
whose kernel consists of the central elements `lamP (ofA a)`, `a ∈ A`.
-/

noncomputable section

open scoped Classical

namespace Langlands.KazhdanPatterson.Matsumoto

open KTheory Equiv TorusExt
open GeneralLinear (monomialRepresentative upperUnipotent transvectionUnit)
open GeneralLinear.Iwasawa (diagonalUnits)

universe u v

variable {F : Type u} [Field F] {A : Type v} [CommGroup A] {c : SteinbergSymbol F A} {m : ℕ}

local notation "U" m => upperUnipotent (m + 1) F

namespace MSet

/-! ### Permutations -/

/-- `lam k` as a permutation. -/
def lamP (k : TorusExt c (m + 1)) : Perm (MSet c m) where
  toFun := lam k
  invFun := lam k⁻¹
  left_inv x := by rw [lam_lam, inv_mul_cancel, lam_one]
  right_inv x := by rw [lam_lam, mul_inv_cancel, lam_one]

/-- `lamS k` as a permutation. -/
def lamSP (k : TorusExt c (m + 1)) : Perm (MSet c m) where
  toFun := lamS k
  invFun := lamS k⁻¹
  left_inv x := by rw [lamS_lamS, mul_inv_cancel, lamS_one]
  right_inv x := by rw [lamS_lamS, inv_mul_cancel, lamS_one]

/-- `mu t` as a permutation. -/
def muP (t₀ : U m) : Perm (MSet c m) where
  toFun := mu t₀
  invFun := mu t₀⁻¹
  left_inv x := by rw [mu_mu, inv_mul_cancel, mu_one]
  right_inv x := by rw [mu_mu, mul_inv_cancel, mu_one]

/-- `muS t` as a permutation. -/
def muSP (t₀ : U m) : Perm (MSet c m) where
  toFun := muS t₀
  invFun := muS t₀⁻¹
  left_inv x := by rw [muS_muS, mul_inv_cancel, muS_one]
  right_inv x := by rw [muS_muS, inv_mul_cancel, muS_one]

theorem eta_bijective (i : Fin m) : Function.Bijective (eta (c := c) i) := by
  constructor
  · intro x y h
    have h' := congrArg (fun z => lam (htil c i)⁻¹ (eta i z)) h
    simp only [eta_eta, lam_lam, inv_mul_cancel, lam_one] at h'
    exact h'
  · intro y
    refine ⟨eta i (lam (htil c i)⁻¹ y), ?_⟩
    rw [eta_eta, lam_lam, mul_inv_cancel, lam_one]

theorem etaS_bijective (j : Fin m) : Function.Bijective (etaS (c := c) j) := by
  constructor
  · intro x y h
    have h' := congrArg (fun z => lamS (htil c j)⁻¹ (etaS j z)) h
    simp only [etaS_etaS, lamS_lamS, mul_inv_cancel, lamS_one] at h'
    exact h'
  · intro y
    refine ⟨etaS j (lamS (htil c j)⁻¹ y), ?_⟩
    rw [etaS_etaS, lamS_lamS, inv_mul_cancel, lamS_one]

/-- `eta i` as a permutation. -/
def etaP (i : Fin m) : Perm (MSet c m) := Equiv.ofBijective _ (eta_bijective i)

/-- `etaS j` as a permutation. -/
def etaSP (j : Fin m) : Perm (MSet c m) := Equiv.ofBijective _ (etaS_bijective j)

@[simp] theorem lamP_apply (k : TorusExt c (m + 1)) (x : MSet c m) : lamP k x = lam k x := rfl
@[simp] theorem lamSP_apply (k : TorusExt c (m + 1)) (x : MSet c m) : lamSP k x = lamS k x := rfl
@[simp] theorem muP_apply (t₀ : U m) (x : MSet c m) : muP t₀ x = mu t₀ x := rfl
@[simp] theorem muSP_apply (t₀ : U m) (x : MSet c m) : muSP t₀ x = muS t₀ x := rfl
@[simp] theorem etaP_apply (i : Fin m) (x : MSet c m) : etaP i x = eta i x := rfl
@[simp] theorem etaSP_apply (j : Fin m) (x : MSet c m) : etaSP j x = etaS j x := rfl

variable (c m) in
/-- The right operations. -/
def rightGens : Set (Perm (MSet c m)) :=
  Set.range lamSP ∪ Set.range muSP ∪ Set.range etaSP

/-! ### The right action on the matrix coordinate -/

theorem right_fst {g : Perm (MSet c m)} (hg : g ∈ Subgroup.closure (rightGens c m)) :
    ∃ M : GeneralLinear (m + 1) F, ∀ x, (g x).1.1 = x.1.1 * M := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with (⟨k, rfl⟩ | ⟨t₀, rfl⟩) | ⟨j, rfl⟩
    · exact ⟨diagonalUnits k.d, fun x => rfl⟩
    · exact ⟨t₀.val, fun x => rfl⟩
    · exact ⟨nmat (simpleSwap j), fun x => rfl⟩
  | one => exact ⟨1, fun x => (mul_one _).symm⟩
  | mul g h _ _ ihg ihh =>
    obtain ⟨M, hM⟩ := ihg
    obtain ⟨N, hN⟩ := ihh
    exact ⟨N * M, fun x => by rw [Perm.mul_apply, hM, hN, mul_assoc]⟩
  | inv g _ ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨M⁻¹, fun x => ?_⟩
    have := hM (g⁻¹ x)
    have e : g (g⁻¹ x) = x := Equiv.apply_symm_apply g x
    rw [e] at this
    rw [this, mul_inv_cancel_right]

/-! ### The base point and transitivity -/

theorem phi_one : phi ((1, 1) : WSet c m) = 1 := by
  rw [phi]
  have : colScal ((1, 1) : WSet c m) = 1 := by
    funext k; simp [colScal]
  rw [this, monomialRepresentative, map_one, map_one, one_mul]

variable (c m) in
/-- The base point `(1, (1, 1))`. -/
def base : MSet c m := ⟨(1, (1, 1)), ⟨1, 1, by unfold IsDecomp; rw [phi_one]; simp⟩⟩

/-- Two points of the Weyl set over the same double coset differ by a central element. -/
theorem eq_rmul_ofA_of_decomp {s : GeneralLinear (m + 1) F} {w w' : WSet c m} {t t' t₂ t₂' : U m}
    (h : IsDecomp s w t t') (h' : IsDecomp s w' t₂ t₂') :
    w = rmul (ofA (w.1.a - w'.1.a)) w' := by
  have hmk : DoubleCoset.mk (U m) (U m) (monomialRepresentative w.2 (colScal w)) =
      DoubleCoset.mk (U m) (U m) (monomialRepresentative w'.2 (colScal w')) := by
    have e1 : DoubleCoset.mk (U m) (U m) (monomialRepresentative w.2 (colScal w)) =
        DoubleCoset.mk (U m) (U m) s :=
      DoubleCoset.eq.mpr ⟨t.val, t.property, t'.val, t'.property, h⟩
    have e2 : DoubleCoset.mk (U m) (U m) (monomialRepresentative w'.2 (colScal w')) =
        DoubleCoset.mk (U m) (U m) s :=
      DoubleCoset.eq.mpr ⟨t₂.val, t₂.property, t₂'.val, t₂'.property, h'⟩
    rw [e1, e2]
  have hp := GeneralLinear.monomialDoubleCoset_bijective.1 (a₁ := (w.2, colScal w))
    (a₂ := (w'.2, colScal w')) hmk
  simp only [Prod.mk.injEq] at hp
  obtain ⟨hσ, hμ⟩ := hp
  have hd : w.1.d = w'.1.d := by
    funext k
    have := congrFun hμ (w.2.symm k)
    simp only [colScal, ← hσ] at this
    rw [Equiv.apply_symm_apply] at this
    exact mul_right_cancel this
  ext1
  · exact TorusExt.eq_mul_ofA_of_d_eq hd |>.trans (by rw [rmul, torusAct_ofA])
  · exact hσ

theorem exists_right_of_fst (s : GeneralLinear (m + 1) F) :
    ∃ g ∈ Subgroup.closure (rightGens c m), (g (base c m)).1.1 = s := by
  set Q : Set (GeneralLinear (m + 1) F) :=
    {s | ∃ g ∈ Subgroup.closure (rightGens c m), (g (base c m)).1.1 = s}
  have hQ1 : (1 : GeneralLinear (m + 1) F) ∈ Q := ⟨1, Subgroup.one_mem _, rfl⟩
  have hQr : ∀ r ∈ rightGens c m, ∀ s ∈ Q, ∃ M, (∀ x, (r x).1.1 = x.1.1 * M) ∧ s * M ∈ Q := by
    intro r hr s ⟨g, hg, hgs⟩
    obtain ⟨M, hM⟩ := right_fst (Subgroup.subset_closure hr)
    refine ⟨M, hM, r * g, Subgroup.mul_mem _ (Subgroup.subset_closure hr) hg, ?_⟩
    rw [Perm.mul_apply, hM, hgs]
  have hQt : ∀ s ∈ Q, ∀ t₀ : U m, s * t₀.val ∈ Q := by
    intro s hs t₀
    obtain ⟨M, hM, hsM⟩ := hQr (muSP t₀) (Or.inl (Or.inr ⟨t₀, rfl⟩)) s hs
    have : M = t₀.val := by
      have := hM (base c m)
      change (1 : GeneralLinear (m + 1) F) * t₀.val = 1 * M at this
      simpa using this.symm
    rwa [this] at hsM
  have hQd : ∀ s ∈ Q, ∀ d : Fin (m + 1) → Fˣ, s * diagonalUnits d ∈ Q := by
    intro s hs d
    obtain ⟨M, hM, hsM⟩ := hQr (lamSP (⟨d, 0⟩ : TorusExt c (m + 1)))
      (Or.inl (Or.inl ⟨_, rfl⟩)) s hs
    have : M = diagonalUnits d := by
      have := hM (base c m)
      change (1 : GeneralLinear (m + 1) F) * diagonalUnits d = 1 * M at this
      simpa using this.symm
    rwa [this] at hsM
  have hQn : ∀ s ∈ Q, ∀ j : Fin m, s * nmat (simpleSwap j) ∈ Q := by
    intro s hs j
    obtain ⟨M, hM, hsM⟩ := hQr (etaSP j) (Or.inr ⟨j, rfl⟩) s hs
    have : M = nmat (simpleSwap j) := by
      have := hM (base c m)
      change (1 : GeneralLinear (m + 1) F) * nmat (simpleSwap j) = 1 * M at this
      simpa using this.symm
    rwa [this] at hsM
  have hQm : ∀ σ : Perm (Fin (m + 1)), ∀ s ∈ Q, ∀ d, s * monomialRepresentative σ d ∈ Q := by
    intro σ
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin m => swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]; trivial
    induction hσ using Submonoid.closure_induction with
    | mem σ hσ =>
      obtain ⟨j, rfl⟩ := hσ
      intro s hs d
      have e : monomialRepresentative (swap j.castSucc j.succ) d =
          nmat (simpleSwap j) * diagonalUnits ((colSign (simpleSwap j))⁻¹ * d) := by
        rw [nmat, diagonalUnits_eq, mul_monomialRepresentative, mul_one]
        congr 1
        funext k
        simp
      rw [e, ← mul_assoc]
      exact hQd _ (hQn s hs j) _
    | one =>
      intro s hs d
      rw [← diagonalUnits_eq]
      exact hQd s hs d
    | mul σ τ _ _ ihσ ihτ =>
      intro s hs d
      have e : monomialRepresentative (σ * τ) d =
          monomialRepresentative σ 1 * monomialRepresentative τ d := by
        rw [mul_monomialRepresentative]
        congr 1
        funext k
        simp
      rw [e, ← mul_assoc]
      exact ihτ _ (ihσ s hs 1) d
  obtain ⟨σ, d, t₁, t₂, hs⟩ := GeneralLinear.exists_unipotent_mul_monomial_mul s
  have h1 : t₁.val ∈ Q := by simpa using hQt 1 hQ1 t₁
  have h2 := hQt _ (hQm σ _ h1 d) t₂
  rw [← hs] at h2
  exact h2

theorem transitive (x : MSet c m) : ∃ g ∈ Subgroup.closure (rightGens c m), g (base c m) = x := by
  obtain ⟨g, hg, hgs⟩ := exists_right_of_fst (c := c) x.1.1
  obtain ⟨t, t', hx⟩ := x.2
  obtain ⟨t₂, t₂', hy⟩ := (g (base c m)).2
  rw [hgs] at hy
  have hw := eq_rmul_ofA_of_decomp hx hy
  refine ⟨lamSP (ofA (x.1.2.1.a - (g (base c m)).1.2.1.a)) * g,
    Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))) hg, ?_⟩
  apply ext'
  · change (g (base c m)).1.1 * diagonalUnits (ofA _ : TorusExt c (m + 1)).d = x.1.1
    rw [hgs, ofA_d, map_one, mul_one]
  · exact hw.symm

/-! ### The extension group -/

variable (c m) in
/-- Matsumoto's extension: the permutations commuting with the right operations. -/
def ext : Subgroup (Perm (MSet c m)) := Subgroup.centralizer (rightGens c m)

theorem comm_of_mem_closure {g : Perm (MSet c m)} (hg : g ∈ ext c m) {r : Perm (MSet c m)}
    (hr : r ∈ Subgroup.closure (rightGens c m)) : r * g = g * r := by
  have : g ∈ Subgroup.centralizer (Subgroup.closure (rightGens c m) : Set (Perm (MSet c m))) := by
    rw [Subgroup.centralizer_closure]; exact hg
  exact Subgroup.mem_centralizer_iff.mp this r hr

theorem ext_fst {g : Perm (MSet c m)} (hg : g ∈ ext c m) (x : MSet c m) :
    (g x).1.1 = (g (base c m)).1.1 * x.1.1 := by
  obtain ⟨r, hr, rfl⟩ := transitive x
  obtain ⟨M, hM⟩ := right_fst hr
  have hc := comm_of_mem_closure hg hr
  have e : g (r (base c m)) = r (g (base c m)) := by
    rw [← Perm.mul_apply, ← hc, Perm.mul_apply]
  rw [e, hM, hM]
  change _ = _ * ((1 : GeneralLinear (m + 1) F) * M)
  rw [one_mul]

theorem ext_eq_of_base {g h : Perm (MSet c m)} (hg : g ∈ ext c m) (hh : h ∈ ext c m)
    (he : g (base c m) = h (base c m)) : g = h := by
  ext1 x
  obtain ⟨r, hr, rfl⟩ := transitive x
  rw [← Perm.mul_apply, ← comm_of_mem_closure hg hr, Perm.mul_apply, he, ← Perm.mul_apply,
    comm_of_mem_closure hh hr, Perm.mul_apply]

variable (c m) in
/-- The projection `Ψ` to `GL_{m+1}(F)`: the matrix coordinate of the image of the base point. -/
def psi : ext c m →* GeneralLinear (m + 1) F where
  toFun g := ((g : Perm (MSet c m)) (base c m)).1.1
  map_one' := rfl
  map_mul' g h := by
    change ((g : Perm (MSet c m)) ((h : Perm (MSet c m)) (base c m))).1.1 = _
    rw [ext_fst g.2]

theorem psi_apply (g : ext c m) : psi c m g = ((g : Perm (MSet c m)) (base c m)).1.1 := rfl

/-! ### The left operations lie in the extension group -/

theorem lamP_mem (k : TorusExt c (m + 1)) : lamP k ∈ ext c m := by
  rw [ext, Subgroup.mem_centralizer_iff]
  rintro r ((⟨k', rfl⟩ | ⟨t₀, rfl⟩) | ⟨j, rfl⟩) <;> ext1 x <;>
    simp only [Perm.mul_apply, lamP_apply, lamSP_apply, muSP_apply, etaSP_apply]
  · exact (lam_lamS k k' x).symm
  · exact (lam_muS k t₀ x).symm
  · exact (lam_etaS k j x).symm

theorem muP_mem (t₀ : U m) : muP t₀ ∈ ext c m := by
  rw [ext, Subgroup.mem_centralizer_iff]
  rintro r ((⟨k', rfl⟩ | ⟨t₁, rfl⟩) | ⟨j, rfl⟩) <;> ext1 x <;>
    simp only [Perm.mul_apply, muP_apply, lamSP_apply, muSP_apply, etaSP_apply]
  · exact (mu_lamS t₀ k' x).symm
  · exact (mu_muS t₀ t₁ x).symm
  · exact (mu_etaS t₀ j x).symm

theorem etaP_mem (i : Fin m) : etaP i ∈ ext c m := by
  rw [ext, Subgroup.mem_centralizer_iff]
  rintro r ((⟨k', rfl⟩ | ⟨t₁, rfl⟩) | ⟨j, rfl⟩) <;> ext1 x <;>
    simp only [Perm.mul_apply, etaP_apply, lamSP_apply, muSP_apply, etaSP_apply]
  · exact (eta_lamS i k' x).symm
  · exact (eta_muS i t₁ x).symm
  · exact (eta_etaS i j x).symm

theorem lamP_mul (k k' : TorusExt c (m + 1)) : lamP (k * k') = lamP k * lamP k' := by
  ext1 x
  simp only [Perm.mul_apply, lamP_apply, lam_lam]

theorem psi_lamP (k : TorusExt c (m + 1)) : psi c m ⟨lamP k, lamP_mem k⟩ = diagonalUnits k.d := by
  change diagonalUnits k.d * 1 = _
  rw [mul_one]

theorem psi_muP (t₀ : U m) : psi c m ⟨muP t₀, muP_mem t₀⟩ = t₀.val := by
  change t₀.val * 1 = _
  rw [mul_one]

theorem psi_etaP (i : Fin m) : psi c m ⟨etaP i, etaP_mem i⟩ = nmat (simpleSwap i) := by
  change nmat (simpleSwap i) * 1 = _
  rw [mul_one]

/-! ### The kernel -/

theorem lamP_ofA_eq_lamSP (a : Additive A) :
    lamP (ofA a : TorusExt c (m + 1)) = lamSP (ofA a) := by
  ext1 x
  apply ext'
  · change diagonalUnits (ofA a : TorusExt c (m + 1)).d * x.1.1 =
      x.1.1 * diagonalUnits (ofA a : TorusExt c (m + 1)).d
    simp
  · change lmul (ofA a) x.1.2 = rmul (ofA a) x.1.2
    simp only [lmul, rmul, torusAct_ofA, ofA_comm]

theorem lamP_ofA_comm (a : Additive A) {g : Perm (MSet c m)} (hg : g ∈ ext c m) :
    lamP (ofA a : TorusExt c (m + 1)) * g = g * lamP (ofA a) := by
  rw [lamP_ofA_eq_lamSP]
  exact Subgroup.mem_centralizer_iff.mp hg _ (Or.inl (Or.inl ⟨_, rfl⟩))

theorem lamP_ofA_injective : Function.Injective (fun a : Additive A =>
    lamP (c := c) (m := m) (ofA a)) := by
  intro a b h
  have := congrArg (fun g : Perm (MSet c m) => (g (base c m)).1.2.1.a) h
  simpa [lamP_apply, lam, lmul] using this

theorem eq_lamP_ofA_of_psi {g : Perm (MSet c m)} (hg : g ∈ ext c m)
    (h1 : (g (base c m)).1.1 = 1) : ∃ a : Additive A, g = lamP (ofA a) := by
  obtain ⟨t, t', hy⟩ := (g (base c m)).2
  rw [h1] at hy
  have hb : IsDecomp (1 : GeneralLinear (m + 1) F) ((1, 1) : WSet c m) 1 1 := by
    unfold IsDecomp; rw [phi_one]; simp
  have hw := eq_rmul_ofA_of_decomp hy hb
  refine ⟨(g (base c m)).1.2.1.a - (1 : TorusExt c (m + 1)).a, ext_eq_of_base hg (lamP_mem _) ?_⟩
  rw [lamP_ofA_eq_lamSP]
  apply ext'
  · change _ = (1 : GeneralLinear (m + 1) F) * diagonalUnits (ofA _ : TorusExt c (m + 1)).d
    rw [h1]; simp
  · exact hw

theorem eq_lamP_of_psi_diag {g : Perm (MSet c m)} (hg : g ∈ ext c m) (d : Fin (m + 1) → Fˣ)
    (hd : (g (base c m)).1.1 = diagonalUnits d) :
    ∃ k : TorusExt c (m + 1), k.d = d ∧ g = lamP k := by
  set k₀ : TorusExt c (m + 1) := ⟨d, 0⟩
  have hmem : g * (lamP k₀)⁻¹ ∈ ext c m := Subgroup.mul_mem _ hg (Subgroup.inv_mem _ (lamP_mem _))
  have h1 : ((g * (lamP k₀)⁻¹) (base c m)).1.1 = 1 := by
    have := (psi c m).map_mul ⟨g, hg⟩ ⟨(lamP k₀)⁻¹, Subgroup.inv_mem _ (lamP_mem _)⟩
    have hinv : psi c m ⟨(lamP k₀)⁻¹, Subgroup.inv_mem _ (lamP_mem _)⟩ = (diagonalUnits d)⁻¹ := by
      have e : (⟨(lamP k₀)⁻¹, Subgroup.inv_mem _ (lamP_mem _)⟩ : ext c m) =
          (⟨lamP k₀, lamP_mem _⟩ : ext c m)⁻¹ := rfl
      rw [e, map_inv, psi_lamP]
    rw [hinv] at this
    change ((g * (lamP k₀)⁻¹) (base c m)).1.1 = (g (base c m)).1.1 * (diagonalUnits d)⁻¹ at this
    rw [this, hd, mul_inv_cancel]
  obtain ⟨a, ha⟩ := eq_lamP_ofA_of_psi hmem h1
  refine ⟨ofA a * k₀, by simp [k₀], ?_⟩
  rw [lamP_mul, ← ha]
  group

theorem exists_mem_psi_monomial (σ : Perm (Fin (m + 1))) :
    ∃ g : ext c m, ∃ d : Fin (m + 1) → Fˣ, psi c m g = monomialRepresentative σ d := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin m => swap i.castSucc i.succ) := by
    rw [Perm.mclosure_swap_castSucc_succ]; trivial
  induction hσ using Submonoid.closure_induction with
  | mem σ hσ =>
    obtain ⟨j, rfl⟩ := hσ
    exact ⟨⟨etaP j, etaP_mem j⟩, colSign (simpleSwap j), psi_etaP j⟩
  | one => exact ⟨1, 1, by rw [map_one, ← diagonalUnits_eq, map_one]⟩
  | mul σ τ _ _ ihσ ihτ =>
    obtain ⟨g, d, hg⟩ := ihσ
    obtain ⟨h, e, hh⟩ := ihτ
    exact ⟨g * h, _, by rw [map_mul, hg, hh, mul_monomialRepresentative]⟩

end MSet

end Langlands.KazhdanPatterson.Matsumoto
