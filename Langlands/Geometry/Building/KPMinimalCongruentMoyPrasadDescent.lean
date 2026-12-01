import Langlands.Geometry.Building.KPUnramifiedLiftChamberShift
import Langlands.Geometry.Building.KPMinimalCongruentRationalFamily
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadLevi
import Langlands.Geometry.Building.KPUnramifiedComparisonRootHelpers
import Langlands.Geometry.Building.KPUnramifiedComparisonLeviContainment
import Langlands.Geometry.Building.ChamberIwahoriProof
import Langlands.Geometry.Building.ChamberExchange
import Langlands.GroupScheme.Rational.GenericCocharacter
import Langlands.GroupScheme.IdentityComponentRationalGalois

/-!
# Descent of the minimal congruent Moy–Prasad groups along a lift

Let `L` be a special-torus apartment lift of building data `P` of `G` over `F`, with
`ι : G(F) → G(K)`, `K = F^ur`, and let `P_{x,r}` be the Moy–Prasad group of KP Definition
13.2.1 for the filtration `Z(F)_r` of KP §9.8 (minimal congruent torus term). This module
proves `ι⁻¹(G(K)ᵐᶜ_{e x, r}) = P_{x,r}` and `ι(P_{x,r}) = G(K)ᵐᶜ_{e x, r} ∩ G(K)^{Aut(K/F)}`
(KP Proposition 9.8.3(2) for this filtration).

The inclusion `P_{x,r} ⊆ ι⁻¹(G(K)ᵐᶜ_{e x, r})` holds because `Z(F)_r` is the `Z`-part of the
right side and the root filtrations of `P` map into those of the lift. At depth zero the
equality is the depth-zero descent of the module `KPUnramifiedLiftParahoricDescent`. For
`r > 0` the proof is:

1. by the module `KPUnramifiedLiftChamberShift`, `g ∈ ι⁻¹(G(K)ᵐᶜ_{e x, r})` lies in the Iwahori
   subgroup of a chamber `C` containing a point `x'` near `x`, so by KP 7.4.9 (the published
   `chamberIwahoriDecomposition`) `g = n · j(z) · u` with `n` (resp. `u`) an ordered product of
   elements of the root groups of the negative (resp. positive) indivisible roots for a
   generic cocharacter `ν` and `z ∈ Z(F)^0`;
2. the Iwahori factorization of `G(K)ᵐᶜ_{e x, r}` for the image of `ν` puts `ι n`, `ι j(z)` and
   `ι u` in `G(K)ᵐᶜ_{e x, r}`, so `z ∈ Z(F)_r`;
3. ordering the indivisible roots positive on `w₀ = ∓ν` by the ratio `a(λ)/a(w₀)` for a
   suitable real cocharacter `λ`, the Iwahori factorization for `λ - c w₀` separates the first
   root factor of an ordered product from the others, and induction puts every root factor in
   `G(K)ᵐᶜ_{e x, r}`; the descent of root filtrations then puts it in `U_{a,x,r} U_{2a,x,r}`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

private instance moyPrasadDescentAffineHom {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

/-! ### Two combinatorial lemmas -/

/-- **Peeling an ordered product.** Let `Q` be a subgroup of a group `H` and `N c`, `Pos c`
subgroups such that `x y ∈ Q` with `x ∈ N c`, `y ∈ Pos c` forces `x, y ∈ Q`. If the factors
`v j` of an ordered product in `Q` carry strictly increasing weights `ρ j` with `v j ∈ N c`
for `ρ j < c` and `v j ∈ Pos c` for `c < ρ j`, then every factor lies in `Q`. -/
theorem mem_of_ofFn_prod_mem_of_strictMono {H : Type*} [Group H] (Q : Subgroup H)
    (N Pos : ℝ → Subgroup H)
    (hI : ∀ (c : ℝ) (x y : H), x ∈ N c → y ∈ Pos c → x * y ∈ Q → x ∈ Q ∧ y ∈ Q) :
    ∀ (n : ℕ) (v : Fin n → H) (ρ : Fin n → ℝ), StrictMono ρ →
      (∀ j c, ρ j < c → v j ∈ N c) → (∀ j c, c < ρ j → v j ∈ Pos c) →
      (List.ofFn v).prod ∈ Q → ∀ j, v j ∈ Q := by
  intro n
  induction n with
  | zero => intro v ρ _ _ _ _ j; exact j.elim0
  | succ n ih =>
    intro v ρ hρ hN hP hprod
    obtain ⟨c, hc0, hcs⟩ : ∃ c, ρ 0 < c ∧ ∀ j : Fin n, c < ρ j.succ := by
      cases n with
      | zero => exact ⟨ρ 0 + 1, by linarith, fun j => j.elim0⟩
      | succ m =>
        have h01 : ρ 0 < ρ (Fin.succ (0 : Fin (m + 1))) := hρ (Fin.succ_pos 0)
        refine ⟨(ρ 0 + ρ (Fin.succ (0 : Fin (m + 1)))) / 2, by linarith, fun j => ?_⟩
        have h1j : ρ (Fin.succ (0 : Fin (m + 1))) ≤ ρ j.succ :=
          hρ.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le j))
        linarith
    rw [List.ofFn_succ, List.prod_cons] at hprod
    have hrest : (List.ofFn fun j : Fin n => v j.succ).prod ∈ Pos c :=
      Subgroup.list_prod_mem _ (List.forall_mem_ofFn_iff.mpr fun j => hP j.succ c (hcs j))
    obtain ⟨h0, hr⟩ := hI c _ _ (hN 0 c hc0) hrest hprod
    have ih' := ih (fun j => v j.succ) (fun j => ρ j.succ) (hρ.comp (Fin.strictMono_succ))
      (fun j c' h => hN j.succ c' h) (fun j c' h => hP j.succ c' h) hr
    intro j
    exact Fin.cases h0 (fun j => ih' j) j

/-- A finite set on which a real function is injective has an enumeration along which the
function is strictly increasing. -/
theorem exists_strictMono_enumeration {α : Type*} {s : Set α} (hs : s.Finite) (ρ : α → ℝ)
    (hρ : Set.InjOn ρ s) :
    ∃ (n : ℕ) (a : Fin n → α), Function.Injective a ∧ Set.range a = s ∧ StrictMono (ρ ∘ a) := by
  classical
  set T : Finset ℝ := hs.toFinset.image ρ with hT
  have hmem : ∀ j : Fin T.card, ∃ b ∈ s, ρ b = T.orderEmbOfFin rfl j := by
    intro j
    obtain ⟨b, hb, hbj⟩ := Finset.mem_image.mp (T.orderEmbOfFin_mem rfl j)
    exact ⟨b, hs.mem_toFinset.mp hb, hbj⟩
  choose a ha hρa using hmem
  have hmono : StrictMono (ρ ∘ a) := by
    intro i j hij
    simp only [Function.comp, hρa]
    exact (T.orderEmbOfFin rfl).strictMono hij
  refine ⟨T.card, a, hmono.injective.of_comp, ?_, hmono⟩
  ext b
  constructor
  · rintro ⟨j, rfl⟩
    exact ha j
  · intro hb
    have hbT : ρ b ∈ (T : Set ℝ) := Finset.mem_image_of_mem ρ (hs.mem_toFinset.mpr hb)
    rw [← Finset.range_orderEmbOfFin T rfl] at hbT
    obtain ⟨j, hj⟩ := hbT
    exact ⟨j, hρ (ha j) hb ((hρa j).trans hj)⟩

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}

/-- The indivisible roots positive on an integral cocharacter `mu` admit an enumeration along
which `a ↦ a(λ)/a(mu)` is strictly increasing, for a suitable real cocharacter `λ`. Distinct
indivisible roots positive on `mu` are not proportional, so `λ` can avoid the finitely many
hyperplanes on which two of these ratios agree. -/
theorem exists_sorted_indivisiblePositiveRoots (hP : P.SatisfiesApartmentAxioms)
    (mu : cocharacterLattice P.S) :
    ∃ (lam : V P.S) (n : ℕ) (a : Fin n → characterLattice P.S), Function.Injective a ∧
      Set.range a = RelativeRoot.indivisiblePositiveRoots P.i mu ∧
      StrictMono fun j => eval P.S (a j) lam / eval P.S (a j) ((1 : ℝ) ⊗ₜ[ℤ] mu) := by
  classical
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hT := P.isMaximalSplitTorus.isSplitSubtorus.1
  set s := RelativeRoot.indivisiblePositiveRoots P.i mu with hs
  have hsfin : s.Finite := (hT.finite_relativeRoots P.i).subset fun a ha => ha.1.1
  set w₀ : V P.S := (1 : ℝ) ⊗ₜ[ℤ] mu with hw₀
  have hpos : ∀ a ∈ s, 0 < eval P.S a w₀ := fun a ha => by
    rw [hw₀, eval_tmul, one_mul]
    exact_mod_cast ha.2
  let Idx := {p : characterLattice P.S × characterLattice P.S | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2}
  have : Finite Idx := ((hsfin.prod hsfin).subset fun p hp => ⟨hp.1, hp.2.1⟩).to_subtype
  let f : Idx → Module.Dual ℝ (V P.S) := fun p =>
    eval P.S p.1.2 w₀ • eval P.S p.1.1 - eval P.S p.1.1 w₀ • eval P.S p.1.2
  obtain ⟨lam, hlam⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f (by
    rintro ⟨⟨a, b⟩, ha, hb, hne⟩
    by_contra hzero
    simp only [not_exists, not_not] at hzero
    have ha0 := (hpos a ha).ne'
    have heval : eval P.S b = (eval P.S b w₀ / eval P.S a w₀) • eval P.S a := by
      apply LinearMap.ext
      intro w
      have hw := hzero w
      simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hw
      rw [LinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff ha0]
      linarith
    have ht : 0 < eval P.S b w₀ / eval P.S a w₀ := div_pos (hpos b hb) (hpos a ha)
    rcases P.apartment.eq_or_double_of_eval_eq_smul hT hP.isAffineRootSystem_extendedAffineRoots
      hP.derivativeRoots_extendedAffineRoots ha.1.1 hb.1.1 ht heval with h | h | h
    · exact hne h.symm
    · exact hb.1.2 a ha.1.1 2 (by norm_num) h.symm
    · exact ha.1.2 b hb.1.1 2 (by norm_num) h.symm)
  have hinj : Set.InjOn (fun a => eval P.S a lam / eval P.S a w₀) s := by
    intro a ha b hb hab
    by_contra hne
    apply hlam ⟨(a, b), ha, hb, hne⟩
    have ha0 := (hpos a ha).ne'
    have hb0 := (hpos b hb).ne'
    simp only at hab
    rw [div_eq_div_iff ha0 hb0] at hab
    simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨n, a, ha, hr, hm⟩ := exists_strictMono_enumeration hsfin _ hinj
  exact ⟨lam, n, a, ha, hr, hm⟩

namespace UnramifiedComparisonTorus.ApartmentLift

variable {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)

local notation "ιK" => rationalExtend F (UnramifiedClosure F) G

/-- The upper fibre of a root lies in the negative half-space of `v_K` if `a(v) < 0`. -/
theorem rootFiber_subset_negativePairingRoots_of_neg (a : characterLattice P.S) (w : V P.S)
    (hw : eval P.S a w < 0) :
    L.rootFiber a ⊆ L.buildingData.negativePairingRoots (L.descentVector w) := by
  intro b hb
  refine ⟨hb.1, ?_⟩
  obtain ⟨m, hm, heq⟩ := L.eval_rootFiber a w hb
  rw [descentVector, heq]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast hm) hw

/-- The upper fibre of a root lies in the positive half-space of `v_K` if `a(v) > 0`. -/
theorem rootFiber_subset_positivePairingRoots_of_pos (a : characterLattice P.S) (w : V P.S)
    (hw : 0 < eval P.S a w) :
    L.rootFiber a ⊆ L.buildingData.positivePairingRoots (L.descentVector w) :=
  fun b hb => ⟨hb.1, L.rootFiber_pos a w hw b hb⟩

/-- `ι(U_a(F)) ⊆ U_{Φ⁻(v_K)}(K)` if `a(v) < 0`. -/
theorem extend_mem_negative_of_neg (a : relativeRoots P.i) (w : V P.S)
    (hw : eval P.S a.1 w < 0) (g : rationalPoints G) (hg : g ∈ P.rootGroup a.1) :
    ιK g ∈ L.buildingData.rootGroupSpan
      (L.buildingData.negativePairingRoots (L.descentVector w)) :=
  (show L.buildingData.rootGroupSpan (L.rootFiber a.1) ≤ L.buildingData.rootGroupSpan
      (L.buildingData.negativePairingRoots (L.descentVector w)) from
    biSup_mono fun _b hb => L.rootFiber_subset_negativePairingRoots_of_neg a.1 w hw hb)
    (L.root_mem_rootFiber a g hg)

/-- `ι(U_a(F)) ⊆ U_{Φ⁺(v_K)}(K)` if `a(v) > 0`. -/
theorem extend_mem_positive_of_pos (a : relativeRoots P.i) (w : V P.S)
    (hw : 0 < eval P.S a.1 w) (g : rationalPoints G) (hg : g ∈ P.rootGroup a.1) :
    ιK g ∈ L.buildingData.rootGroupSpan
      (L.buildingData.positivePairingRoots (L.descentVector w)) :=
  (show L.buildingData.rootGroupSpan (L.rootFiber a.1) ≤ L.buildingData.rootGroupSpan
      (L.buildingData.positivePairingRoots (L.descentVector w)) from
    biSup_mono fun _b hb => L.rootFiber_subset_positivePairingRoots_of_pos a.1 w hw hb)
    (L.root_mem_rootFiber a g hg)

/-- **Separating the root factors of an ordered product.** Let `a j` be relative roots that
are positive on `w₀`, ordered so that `a(λ)/a(w₀)` strictly increases, and let `u j ∈ U_{a j}(F)`.
If `ι(∏ u j) ∈ G(K)ᵐᶜ_{e y, r}` with `r > 0`, then every `ι(u j)` lies in
`G(K)ᵐᶜ_{e y, r}`. -/
theorem extend_mem_of_ofFn_prod_mem (y : P.Apartment) (r : ℝ≥0) (hr : 0 < r)
    (lam w₀ : V P.S) (n : ℕ) (a : Fin n → characterLattice P.S)
    (ha : ∀ j, a j ∈ relativeRoots P.i) (hw₀ : ∀ j, 0 < eval P.S (a j) w₀)
    (hmono : StrictMono fun j => eval P.S (a j) lam / eval P.S (a j) w₀)
    (u : Fin n → rationalPoints G) (hu : ∀ j, u j ∈ P.rootGroup (a j))
    (hprod : ιK (List.ofFn u).prod ∈
      L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e y) r) :
    ∀ j, ιK (u j) ∈
      L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e y) r := by
  refine mem_of_ofFn_prod_mem_of_strictMono
    (L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e y) r)
    (fun c => L.buildingData.rootGroupSpan
      (L.buildingData.negativePairingRoots (L.descentVector (lam - c • w₀))))
    (fun c => L.buildingData.rootGroupSpan
      (L.buildingData.positivePairingRoots (L.descentVector (lam - c • w₀))))
    ?_ n (fun j => ιK (u j)) _ hmono ?_ ?_ ?_
  · intro c x z hx hz hxz
    obtain ⟨h1, -, h3⟩ := L.buildingData.minimalCongruentMoyPrasad_iwahoriFactorization
      L.centralizer_isTorus (L.descentVector (lam - c • w₀)) (L.e y) r hr x hx 1
      (Subgroup.one_mem _) z hz (by rwa [mul_one])
    exact ⟨h1, h3⟩
  · intro j c hc
    have h0 := hw₀ j
    have hlt : eval P.S (a j) lam < c * eval P.S (a j) w₀ := (div_lt_iff₀ h0).mp hc
    refine L.extend_mem_negative_of_neg ⟨a j, ha j⟩ _ ?_ (u j) (hu j)
    simp only [map_sub, map_smul, smul_eq_mul]
    linarith
  · intro j c hc
    have h0 := hw₀ j
    have hlt : c * eval P.S (a j) w₀ < eval P.S (a j) lam := (lt_div_iff₀ h0).mp hc
    refine L.extend_mem_positive_of_pos ⟨a j, ha j⟩ _ ?_ (u j) (hu j)
    simp only [map_sub, map_smul, smul_eq_mul]
    linarith
  · have hl : (List.ofFn fun j => ιK (u j)) = (List.ofFn u).map ιK := by
      rw [List.map_ofFn]
      rfl
    rw [hl, ← map_list_prod]
    exact hprod

/-- Elements of a depth-zero chamber block lie in the root group. -/
theorem chamberRootBlock_false_subset_rootGroup (x : P.Apartment) (a : characterLattice P.S)
    (g : rationalPoints G) (hg : g ∈ P.apartment.chamberRootBlock x false a) :
    g ∈ P.rootGroup a := by
  have hg' : g ∈ P.apartment.filtrationBlock x (fun _ => 0) a := by
    simpa [KPApartmentData.chamberRootBlock] using hg
  exact P.apartment.filtrationBlock_subset_rootGroupPoints x _ a hg'

/-- A depth-`r` block lies in `P_{x,r}`. -/
theorem filtrationBlock_le_minimalCongruentMoyPrasad (h : P.MinimalCongruentCentralizerOrder)
    (x : P.Apartment) (a : relativeRoots P.i) (r : ℝ≥0) (g : rationalPoints G)
    (hg : g ∈ P.apartment.filtrationBlock x (fun _ => (r : ℝ)) a.1) :
    g ∈ P.minimalCongruentMoyPrasad h x r := by
  apply le_sup_right (a := (P.minimalCongruentCentralizerFiltration h).image r)
  exact (le_iSup (fun b : relativeRoots P.i =>
    Subgroup.closure (P.apartment.filtrationBlock x (fun _ => (r : ℝ)) b)) a)
    (Subgroup.subset_closure hg)

/-- **Positive-depth descent.** For `r > 0`, `ι⁻¹(G(K)ᵐᶜ_{e x, r}) ⊆ P_{x,r}`. -/
theorem comap_minimalCongruentMoyPrasad_le (hP : P.SatisfiesApartmentAxioms)
    (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment) (r : ℝ≥0) (hr : 0 < r) :
    (L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r).comap ιK ≤
      P.minimalCongruentMoyPrasad h x r := by
  classical
  intro g hg
  have hQ := L.isRationalMoyPrasadFamily_minimalCongruent hP h
  obtain ⟨C, x', hC, hx'C, hle⟩ := L.exists_chamber_comap_minimalCongruentMoyPrasad_le hP x r hr
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  obtain ⟨ν, hν⟩ := P.isMaximalSplitTorus.isSplitSubtorus.1.exists_genericCocharacter P.i
  obtain ⟨lamN, nneg, aneg, haneg, hrneg, hmonoN⟩ :=
    exists_sorted_indivisiblePositiveRoots hP (-ν)
  obtain ⟨lamP, npos, apos, hapos, hrpos, hmonoP⟩ := exists_sorted_indivisiblePositiveRoots hP ν
  obtain ⟨-, hIw, -⟩ := P.chamberIwahoriDecomposition hP C x' ν hC hx'C hν
  obtain ⟨hpar, -, -, -, -, -, hord⟩ := hIw
  have hgC : g ∈ P.chamberIwahori C := hpar ▸ hle hg
  obtain ⟨-, -, -, -, -, hrange⟩ := hord false nneg npos aneg apos haneg hrneg hapos hrpos
  obtain ⟨⟨n, z, u⟩, hp⟩ := (Set.ext_iff.mp hrange g).mpr hgC
  subst hp
  -- Root memberships and signs.
  have hnegmem : ∀ j, aneg j ∈ RelativeRoot.indivisiblePositiveRoots P.i (-ν) :=
    fun j => hrneg ▸ Set.mem_range_self j
  have hposmem : ∀ j, apos j ∈ RelativeRoot.indivisiblePositiveRoots P.i ν :=
    fun j => hrpos ▸ Set.mem_range_self j
  have hnroot : ∀ j, (n j : rationalPoints G) ∈ P.rootGroup (aneg j) :=
    fun j => chamberRootBlock_false_subset_rootGroup x' (aneg j) _ (n j).2
  have huroot : ∀ j, (u j : rationalPoints G) ∈ P.rootGroup (apos j) :=
    fun j => chamberRootBlock_false_subset_rootGroup x' (apos j) _ (u j).2
  set nu0 : V P.S := (1 : ℝ) ⊗ₜ[ℤ] ν with hnu0
  have hnegsign : ∀ j, eval P.S (aneg j) nu0 < 0 := fun j => by
    have h2 := (hnegmem j).2
    rw [map_neg] at h2
    rw [hnu0, eval_tmul, one_mul]
    exact_mod_cast neg_pos.mp h2
  have hpossign : ∀ j, 0 < eval P.S (apos j) nu0 := fun j => by
    rw [hnu0, eval_tmul, one_mul]
    exact_mod_cast (hposmem j).2
  -- The three factors.
  set N := (List.ofFn fun j => (n j : rationalPoints G)).prod with hN
  set U := (List.ofFn fun j => (u j : rationalPoints G)).prod with hU
  have hgQ : ιK N * ιK (rationalPoints.map P.centralizer.j (z : rationalPoints P.centralizer.Z)) *
      ιK U ∈ L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r := by
    rw [← map_mul, ← map_mul]
    exact hg
  have hNspan : ιK N ∈ L.buildingData.rootGroupSpan
      (L.buildingData.negativePairingRoots (L.descentVector nu0)) := by
    rw [hN, map_list_prod, List.map_ofFn]
    exact Subgroup.list_prod_mem _ (List.forall_mem_ofFn_iff.mpr fun j =>
      L.extend_mem_negative_of_neg ⟨aneg j, (hnegmem j).1.1⟩ nu0 (hnegsign j) _ (hnroot j))
  have hUspan : ιK U ∈ L.buildingData.rootGroupSpan
      (L.buildingData.positivePairingRoots (L.descentVector nu0)) := by
    rw [hU, map_list_prod, List.map_ofFn]
    exact Subgroup.list_prod_mem _ (List.forall_mem_ofFn_iff.mpr fun j =>
      L.extend_mem_positive_of_pos ⟨apos j, (hposmem j).1.1⟩ nu0 (hpossign j) _ (huroot j))
  have hzspan := L.centralizer_mem_pairingLeviSpan_descent_tmul ν (z : rationalPoints P.centralizer.Z)
  obtain ⟨hNQ, hzQ, hUQ⟩ := L.buildingData.minimalCongruentMoyPrasad_iwahoriFactorization
    L.centralizer_isTorus (L.descentVector nu0) (L.e x) r hr _ hNspan _ hzspan _ hUspan hgQ
  -- The central factor.
  have hzmem : rationalPoints.map P.centralizer.j (z : rationalPoints P.centralizer.Z) ∈
      P.minimalCongruentMoyPrasad h x r := by
    have hz' : (z : rationalPoints P.centralizer.Z) ∈ P.minimalCongruentCentralizerPoints r := by
      rw [← L.comap_centralizer_minimalCongruentMoyPrasad_eq x r]
      exact hzQ
    exact (P.minimalCongruentCentralizerFiltration h).image_le_moyPrasad x r
      (Subgroup.mem_map_of_mem _ hz')
  -- The root factors.
  have hNmem : N ∈ P.minimalCongruentMoyPrasad h x r := by
    have hpeel := L.extend_mem_of_ofFn_prod_mem x r hr lamN ((1 : ℝ) ⊗ₜ[ℤ] (-ν)) nneg aneg
      (fun j => (hnegmem j).1.1)
      (fun j => by rw [eval_tmul, one_mul]; exact_mod_cast (hnegmem j).2) hmonoN
      (fun j => (n j : rationalPoints G)) hnroot hNQ
    exact Subgroup.list_prod_mem _ (List.forall_mem_ofFn_iff.mpr fun j =>
      filtrationBlock_le_minimalCongruentMoyPrasad h x ⟨aneg j, (hnegmem j).1.1⟩ r _
        (hQ.mem_filtrationBlock x ⟨aneg j, (hnegmem j).1.1⟩ r _ (hnroot j) (hpeel j)))
  have hUmem : U ∈ P.minimalCongruentMoyPrasad h x r := by
    have hpeel := L.extend_mem_of_ofFn_prod_mem x r hr lamP ((1 : ℝ) ⊗ₜ[ℤ] ν) npos apos
      (fun j => (hposmem j).1.1)
      (fun j => by rw [eval_tmul, one_mul]; exact_mod_cast (hposmem j).2) hmonoP
      (fun j => (u j : rationalPoints G)) huroot hUQ
    exact Subgroup.list_prod_mem _ (List.forall_mem_ofFn_iff.mpr fun j =>
      filtrationBlock_le_minimalCongruentMoyPrasad h x ⟨apos j, (hposmem j).1.1⟩ r _
        (hQ.mem_filtrationBlock x ⟨apos j, (hposmem j).1.1⟩ r _ (huroot j) (hpeel j)))
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hNmem hzmem) hUmem

/-- **Descent of `G(K)ᵐᶜ_{e x, r}`** (KP Proposition 9.8.3(2) for the minimal congruent
filtration): `ι⁻¹(G(K)ᵐᶜ_{e x, r}) = P_{x,r}` for every `r ≥ 0`. -/
theorem comap_minimalCongruentMoyPrasad_eq (hP : P.SatisfiesApartmentAxioms)
    (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment) (r : ℝ≥0) :
    (L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r).comap ιK =
      P.minimalCongruentMoyPrasad h x r := by
  have hQ := L.isRationalMoyPrasadFamily_minimalCongruent hP h
  apply le_antisymm
  · rcases eq_zero_or_pos r with rfl | hr
    · rw [L.buildingData.minimalCongruentMoyPrasad_zero, L.comap_moyPrasad_zero hP]
      exact ((P.minimalCongruentCentralizerFiltration h).moyPrasad_zero x).ge
    · exact L.comap_minimalCongruentMoyPrasad_le hP h x r hr
  · apply sup_le
    · rw [CentralizerFiltration.image, Subgroup.map_le_iff_le_comap]
      exact (L.comap_centralizer_minimalCongruentMoyPrasad_eq x r).ge
    · rw [KPApartmentData.sharpFiltration_eq_iSup]
      exact iSup_le fun a => hQ.filtration_le x a r

/-- The points of `G(K)` fixed by `Aut(K/F)` are the image of `G(F)`. -/
theorem mem_fixed_iff (g : rationalPoints (baseChanged F (UnramifiedClosure F) G)) :
    g ∈ (GaloisPoint.fixedSubgroup F (UnramifiedClosure F) G).comap
        (baseChangeCoeffEquiv F (UnramifiedClosure F) G).toMonoidHom ↔
      ∃ g₀ : rationalPoints G, ιK g₀ = g := by
  constructor
  · intro hg
    apply exists_rationalExtend_eq_of_fixed_of_isGalois
    intro σ
    apply (baseChangeCoeffEquiv F (UnramifiedClosure F) G).injective
    rw [baseChangeCoeffEquiv_rationalConjugate]
    exact hg σ
  · rintro ⟨g₀, rfl⟩ σ
    change GaloisPoint.conjugate F (UnramifiedClosure F) G σ
      (baseChangeCoeffEquiv F (UnramifiedClosure F) G (ιK g₀)) =
        baseChangeCoeffEquiv F (UnramifiedClosure F) G (ιK g₀)
    rw [← baseChangeCoeffEquiv_rationalConjugate, rationalExtend_eq_baseChangeSectionHom,
      rationalConjugate_baseChangeSectionHom]

/-- **Image form of the descent**: `ι(P_{x,r}) = G(K)ᵐᶜ_{e x, r} ∩ G(K)^{Aut(K/F)}`. -/
theorem map_minimalCongruentMoyPrasad_eq (hP : P.SatisfiesApartmentAxioms)
    (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment) (r : ℝ≥0) :
    (P.minimalCongruentMoyPrasad h x r).map ιK =
      L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r ⊓
        (GaloisPoint.fixedSubgroup F (UnramifiedClosure F) G).comap
          (baseChangeCoeffEquiv F (UnramifiedClosure F) G).toMonoidHom := by
  rw [← L.comap_minimalCongruentMoyPrasad_eq hP h x r]
  apply le_antisymm
  · rintro _ ⟨g₀, hg₀, rfl⟩
    exact ⟨hg₀, (mem_fixed_iff (ιK g₀)).mpr ⟨g₀, rfl⟩⟩
  · rintro g ⟨hgQ, hgfix⟩
    obtain ⟨g₀, rfl⟩ := (mem_fixed_iff g).mp hgfix
    exact ⟨g₀, hgQ, rfl⟩

end UnramifiedComparisonTorus.ApartmentLift

end ParahoricBuildingData

end Langlands.Geometry.Building
