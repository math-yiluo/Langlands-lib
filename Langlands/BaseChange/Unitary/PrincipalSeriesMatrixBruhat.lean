import Langlands.BaseChange.Unitary.PrincipalSeriesBruhatJacquet
import Langlands.Group.GL.BruhatNormalForm

/-!
# Bruhat data for Borel data realized in products of general linear groups

Let `G` carry Borel data `(M, U, P)` and let `e : G →* ∏_s GL_n(L_s)` be an injective
homomorphism into a product of general linear groups over fields such that `M`, `U` and `P`
are the preimages of the diagonal, upper unipotent and upper triangular matrices, `M`
contains an element whose components have distinct diagonal entries, and every element of
`G` lies in `P m P` for some `m ∈ G` with monomial image. Then the Weyl group `N_G(M)/Z_G(M)`
is finite, its elements are represented by elements with monomial image, the double cosets
`P x⁻¹ P` of Weyl representatives are distinct and cover `G`, and conjugation by such
representatives maps elements of `U` that land in `P` into `U`. These are the Bruhat
hypotheses of `BorelData.jacquetStatement_of_bruhat`.
-/

noncomputable section

open scoped NNReal

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open Langlands.Group.RelativeWeyl
open Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm

universe u v w

namespace BorelData

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A realization of Borel data in a product of general linear groups over fields: an
injective homomorphism under which `M`, `U` and `P` are the preimages of the diagonal, the
upper unipotent and the upper triangular matrices, with a regular element of `M` and a
Bruhat decomposition by elements with monomial image. -/
structure MatrixModel (B : BorelData G) (n : ℕ) {S : Type v} (L : S → Type w)
    [∀ s, Field (L s)] where
  /-- The matrix realization. -/
  toHom : G →* ∀ s, GeneralLinear n (L s)
  injective : Function.Injective toHom
  mem_M_iff : ∀ g, g ∈ B.borel.M ↔ ∀ s, Matrix.IsDiag (toHom g s).val
  mem_U_iff : ∀ g, g ∈ B.borel.U ↔ toHom g ∈ piUpper n L
  mem_P_iff : ∀ g, g ∈ B.borel.P ↔ toHom g ∈ piTriangular n L
  regular : ∃ t ∈ B.borel.M, ∀ s, Function.Injective fun i => (toHom t s).val i i
  bruhat : ∀ g, ∃ p ∈ B.borel.P, ∃ m, IsPiMonomial (toHom m) ∧ ∃ q ∈ B.borel.P,
    g = p * m * q

namespace MatrixModel

variable {B : BorelData G} {n : ℕ} {S : Type v} {L : S → Type w} [∀ s, Field (L s)]
  (X : B.MatrixModel n L)
include X

/-- Diagonal entries of a component of an element of `M`, as units. -/
theorem exists_diagonalUnits {t : G} (ht : t ∈ B.borel.M) (s : S) :
    ∃ a : Fin n → (L s)ˣ, X.toHom t s = Iwasawa.diagonalUnits a :=
  exists_diagonalUnits_of_isDiag ((X.mem_M_iff t).mp ht s)

/-- The regular element as a diagonal matrix with distinct entries. -/
theorem exists_regular_diagonalUnits :
    ∃ t ∈ B.borel.M, ∀ s, ∃ a : Fin n → (L s)ˣ, Function.Injective (fun i => (a i : L s)) ∧
      X.toHom t s = Iwasawa.diagonalUnits a := by
  obtain ⟨t, ht, hreg⟩ := X.regular
  refine ⟨t, ht, fun s => ?_⟩
  obtain ⟨a, ha⟩ := X.exists_diagonalUnits ht s
  refine ⟨a, fun i j hij => hreg s ?_, ha⟩
  simp only [ha, Iwasawa.diagonalUnits_val, Matrix.diagonal_apply_eq]
  exact hij

theorem M_le_P : B.borel.M ≤ B.borel.P := by
  intro t ht
  rw [X.mem_P_iff]
  refine (Subgroup.mem_pi _).mpr fun s _ => ?_
  rw [mem_upperTriangularSubgroup_iff]
  intro i j hij
  exact (X.mem_M_iff t).mp ht s hij.ne'

/-- The torus is commutative. -/
theorem M_le_centralizer : B.borel.M ≤ centralizer B.borel.M := by
  intro t ht
  rw [Subgroup.mem_centralizer_iff]
  intro t' ht'
  apply X.injective
  rw [map_mul, map_mul]
  funext s
  obtain ⟨a, ha⟩ := X.exists_diagonalUnits ht s
  obtain ⟨a', ha'⟩ := X.exists_diagonalUnits ht' s
  change X.toHom t' s * X.toHom t s = X.toHom t s * X.toHom t' s
  rw [ha, ha', ← map_mul, ← map_mul, mul_comm]

/-- The torus is its own centralizer. -/
theorem mem_M_of_mem_centralizer {c : G} (hc : c ∈ centralizer B.borel.M) :
    c ∈ B.borel.M := by
  obtain ⟨t, ht, hreg⟩ := X.exists_regular_diagonalUnits
  rw [X.mem_M_iff]
  intro s
  obtain ⟨a, ha, hta⟩ := hreg s
  refine isDiag_of_comm_diagonalUnits a ha ?_
  have h := congrArg (fun g => X.toHom g s) (Subgroup.mem_centralizer_iff.mp hc t ht)
  simp only [map_mul, Pi.mul_apply, hta] at h
  exact h

/-- Elements of the normalizer of `M` have monomial image. -/
theorem isPiMonomial_of_mem_normalizer {x : G} (hx : x ∈ normalizer B.borel.M) :
    IsPiMonomial (X.toHom x) := by
  obtain ⟨t, ht, hreg⟩ := X.exists_regular_diagonalUnits
  intro s
  obtain ⟨a, ha, hta⟩ := hreg s
  have hxt : x * t * x⁻¹ ∈ B.borel.M := (Subgroup.mem_normalizer_iff.mp hx t).mp ht
  refine isMonomial_of_conj_diag a ha ((X.mem_M_iff _).mp hxt s) ?_
  rw [← hta]
  have h : X.toHom (x * t * x⁻¹) * X.toHom x = X.toHom x * X.toHom t := by
    rw [← map_mul, ← map_mul]
    group
  exact congrFun h s

/-- Elements with monomial image normalize `M`. -/
theorem mem_normalizer_of_isPiMonomial {m : G} (hm : IsPiMonomial (X.toHom m)) :
    m ∈ normalizer B.borel.M := by
  refine Subgroup.mem_normalizer_iff.mpr fun t => ?_
  rw [X.mem_M_iff, X.mem_M_iff]
  simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply]
  refine forall_congr' fun s => ⟨fun h => isDiag_monomial_conj (hm s) h, fun h => ?_⟩
  have h' := isDiag_monomial_conj (isMonomial_inv (hm s)) h
  rwa [show (X.toHom m s)⁻¹ * (X.toHom m s * X.toHom t s * (X.toHom m s)⁻¹) *
    (X.toHom m s)⁻¹⁻¹ = X.toHom t s by group] at h'

/-- Two elements of the normalizer with `x⁻¹ y ∈ M` have the same Weyl class. -/
theorem mk_eq_mk_of_inv_mul_mem {x y : normalizer B.borel.M}
    (h : (x : G)⁻¹ * y ∈ B.borel.M) : (QuotientGroup.mk x : B.W) = QuotientGroup.mk y := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  exact X.M_le_centralizer h

/-- The Weyl group is finite. -/
theorem finite_W [Finite S] : Finite B.W := by
  classical
  have hmon (q : B.W) (s : S) : ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → (L s)ˣ),
      X.toHom ((Quotient.out q : normalizer B.borel.M) : G)⁻¹ s =
        Iwasawa.diagonalUnits d * permutation n (L s) σ :=
    X.isPiMonomial_of_mem_normalizer (inv_mem (Quotient.out q).property) s
  choose σ d hσd using hmon
  refine Finite.of_injective (fun q s => σ q s) fun q q' hqq' => ?_
  have hs : ∀ s, σ q s = σ q' s := congrFun hqq'
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
  refine (X.mk_eq_mk_of_inv_mul_mem ?_).symm
  rw [X.mem_M_iff]
  intro s
  have e : X.toHom (((Quotient.out q' : normalizer B.borel.M) : G)⁻¹ *
      (Quotient.out q : normalizer B.borel.M)) s =
      X.toHom ((Quotient.out q' : normalizer B.borel.M) : G)⁻¹ s *
        (X.toHom ((Quotient.out q : normalizer B.borel.M) : G)⁻¹ s)⁻¹ := by
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, inv_inv]
  rw [e, hσd q' s, hσd q s, hs s, monomial_mul_inv_of_perm_eq]
  exact isDiag_diagonalUnits _

/-- **Bruhat decomposition.** For Weyl representatives `rep w`, the double cosets
`P (rep w)⁻¹ P` are pairwise distinct and cover `G`. -/
theorem bijective_doubleCoset (rep : B.W → normalizer B.borel.M)
    (hrep : ∀ w, (QuotientGroup.mk (rep w) : B.W) = w) :
    Function.Bijective fun w => DoubleCoset.mk B.borel.P B.borel.P ((rep w : G))⁻¹ := by
  constructor
  · intro w w' h
    obtain ⟨b, hb, b', hb', he⟩ := DoubleCoset.eq.mp h
    rw [← hrep w, ← hrep w']
    refine (X.mk_eq_mk_of_inv_mul_mem ?_).symm
    rw [X.mem_M_iff]
    intro s
    have he' : X.toHom ((rep w' : G))⁻¹ s =
        X.toHom b s * X.toHom ((rep w : G))⁻¹ s * X.toHom b' s := by
      rw [he, map_mul, map_mul]
      rfl
    obtain ⟨d, hd⟩ := monomial_eq_diag_mul_of_mem_doubleCoset
      (X.isPiMonomial_of_mem_normalizer (inv_mem (rep w).property) s)
      (X.isPiMonomial_of_mem_normalizer (inv_mem (rep w').property) s)
      ((Subgroup.mem_pi _).mp ((X.mem_P_iff b).mp hb) s trivial)
      ((Subgroup.mem_pi _).mp ((X.mem_P_iff b').mp hb') s trivial) he'
    have h1 : X.toHom ((rep w' : G))⁻¹ s * (X.toHom ((rep w : G))⁻¹ s)⁻¹ =
        Iwasawa.diagonalUnits d := by
      rw [hd, mul_inv_cancel_right]
    have h2 : X.toHom (((rep w' : G))⁻¹ * rep w) s =
        X.toHom ((rep w' : G))⁻¹ s * (X.toHom ((rep w : G))⁻¹ s)⁻¹ := by
      simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, inv_inv]
    rw [h2, h1]
    exact isDiag_diagonalUnits d
  · intro q
    induction q using Quotient.inductionOn' with
    | h g =>
    obtain ⟨p, hp, m, hm, p', hp', rfl⟩ := X.bruhat g
    have hmN : m⁻¹ ∈ normalizer B.borel.M :=
      inv_mem (X.mem_normalizer_of_isPiMonomial hm)
    refine ⟨QuotientGroup.mk ⟨m⁻¹, hmN⟩, ?_⟩
    have hc := QuotientGroup.eq.mp (hrep (QuotientGroup.mk ⟨m⁻¹, hmN⟩))
    rw [Subgroup.mem_subgroupOf] at hc
    have hcM := X.mem_M_of_mem_centralizer hc
    set x := rep (QuotientGroup.mk ⟨m⁻¹, hmN⟩)
    change DoubleCoset.mk _ _ ((x : G))⁻¹ = DoubleCoset.mk _ _ (p * m * p')
    have hcM' : (x : G)⁻¹ * m⁻¹ ∈ B.borel.M := hcM
    refine DoubleCoset.eq.mpr ⟨p * ((x : G)⁻¹ * m⁻¹)⁻¹, mul_mem hp (X.M_le_P (inv_mem hcM')),
      p', hp', ?_⟩
    group

/-- Conjugation by the inverse of an element of the normalizer maps the elements of `U`
that it sends into `P` into `U`. -/
theorem conj_mem_U {x : G} (hx : x ∈ normalizer B.borel.M) {h : G} (hh : h ∈ B.borel.U)
    (hP : x⁻¹ * h * x ∈ B.borel.P) : x⁻¹ * h * x ∈ B.borel.U := by
  rw [X.mem_U_iff] at hh ⊢
  rw [X.mem_P_iff] at hP
  have hm := X.isPiMonomial_of_mem_normalizer (inv_mem hx)
  refine (Subgroup.mem_pi _).mpr fun s _ => ?_
  have e : X.toHom (x⁻¹ * h * x) s = X.toHom x⁻¹ s * X.toHom h s * (X.toHom x⁻¹ s)⁻¹ := by
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, inv_inv]
  have hPs := (Subgroup.mem_pi _).mp hP s trivial
  rw [e] at hPs ⊢
  exact monomial_conj_mem_upperUnipotent (hm s) ((Subgroup.mem_pi _).mp hh s trivial) hPs

omit X in
/-- A matrix model of Borel data restricts to a closed subgroup containing `M` whose elements
have Bruhat decompositions inside the subgroup. -/
def restrict (X : B.MatrixModel n L) (H : Subgroup G) (hH : IsClosed (H : Set G))
    (hM : B.borel.M ≤ H)
    (hbruhat : ∀ g ∈ H, ∃ p ∈ B.borel.P, p ∈ H ∧ ∃ m ∈ H, IsPiMonomial (X.toHom m) ∧
      ∃ q ∈ B.borel.P, q ∈ H ∧ g = p * m * q) :
    (B.restrict H hH hM).MatrixModel n L where
  toHom := X.toHom.comp H.subtype
  injective := X.injective.comp Subtype.val_injective
  mem_M_iff g := X.mem_M_iff g
  mem_U_iff g := X.mem_U_iff g
  mem_P_iff g := X.mem_P_iff g
  regular := by
    obtain ⟨t, ht, hreg⟩ := X.regular
    exact ⟨⟨t, hM ht⟩, ht, hreg⟩
  bruhat g := by
    obtain ⟨p, hp, hpH, m, hmH, hm, q, hq, hqH, he⟩ := hbruhat g g.property
    exact ⟨⟨p, hpH⟩, hp, ⟨m, hmH⟩, hm, ⟨q, hqH⟩, hq, Subtype.ext he⟩

end MatrixModel

/-- **Jacquet modules of principal series from a matrix model.** If the Borel data admit a
matrix model over finitely many fields, `B\G` is compact, `U` is a limit of compact
subgroups, the Levi projection `P → M` is continuous and
`δ_U(l) δ_U(x⁻¹ l x) = δ_{U ∩ x U x⁻¹}(l)²` for every `x` normalizing `M` and `l ∈ M`, then
the Jacquet module of every unramified principal series has a filtration whose graded pieces
are the characters `δ_B^{1/2} χ^w`, one for each Weyl element `w`. -/
theorem jacquetStatement_of_matrixModel [NonarchimedeanGroup G] [LocallyCompactSpace G]
    [T2Space G] [SigmaCompactSpace G] {B : BorelData G}
    [CompactSpace (Induction.LeftQuotient B.borel.P)] {n : ℕ} {S : Type v} [Finite S]
    {L : S → Type w} [∀ s, Field (L s)] (X : B.MatrixModel n L)
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hproj : Continuous B.decomposition.projection)
    (hmod : ∀ (x : normalizer B.borel.M) (l : B.borel.M),
      (B.borel.modulus l : ℝ≥0) * B.borel.modulus (B.leviConj x l) =
        (B.cellModulus x l : ℝ≥0) ^ 2) :
    B.JacquetStatement := by
  have := X.finite_W
  exact B.jacquetStatement_of_bruhat hlim hproj (fun w => Quotient.out w)
    (fun w => QuotientGroup.out_eq' w)
    (X.bijective_doubleCoset _ fun w => QuotientGroup.out_eq' w)
    (fun w h hh hP => X.conj_mem_U (Quotient.out w).property hh hP) (fun w l => hmod _ l)

end BorelData

end Langlands.BaseChange.Unitary.PrincipalSeries
