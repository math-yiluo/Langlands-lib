import Langlands.BaseChange.Unitary.PrincipalSeriesCellModulus
import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixBruhat
import Langlands.Group.GL.UpperUnipotentFactorizationProof

/-!
# Bruhat cells of Borel data realized in products of general linear groups

Let `X` be a matrix model of Borel data `(M, U, P)` of `G` in `∏_s GL_n(L_s)`
(`BorelData.MatrixModel`), and let the opposite subgroup `Ū` be the preimage of the lower
unipotent elements. For `x` normalizing `M` the image of `x` is monomial, and Shalika's
factorization `U = U_w⁺ U_w⁻` of the upper unipotent group of `GL_n`
(`GeneralLinear.upperUnipotentFactorization`) gives, when the factors of elements of `U`
come from `G`, a homeomorphism `(U ∩ x U x⁻¹) × (U ∩ x Ū x⁻¹) ≃ U`, `(a, v) ↦ a v⁻¹`
(`MatrixModel.exists_cellDecomposition`). If moreover an automorphism `θ` of `G` acts as the
inverse transpose in the model, the Haar modulus identity of the cells holds and
`B.JacquetStatement` follows (`MatrixModel.jacquetStatement_of_inverseTranspose`).
-/

noncomputable section

namespace Langlands.GeneralLinear

section InverseTranspose

variable {n : ℕ} {K : Type*} [Field K]

theorem inverseTranspose_mem_lowerUnipotent_iff (g : GeneralLinear n K) :
    inverseTranspose n K g ∈ lowerUnipotent n K ↔ g ∈ upperUnipotent n K := by
  rw [← inv_mem_iff (H := upperUnipotent n K), mem_lowerUnipotent_iff, mem_upperUnipotent_iff]
  simp only [inverseTranspose_entry]
  exact and_congr ⟨fun h i j hij => h j i hij, fun h i j hij => h j i hij⟩ Iff.rfl

theorem inverseTranspose_mem_upperUnipotent_iff (g : GeneralLinear n K) :
    inverseTranspose n K g ∈ upperUnipotent n K ↔ g ∈ lowerUnipotent n K := by
  rw [← inv_mem_iff (H := lowerUnipotent n K), mem_lowerUnipotent_iff, mem_upperUnipotent_iff]
  simp only [inverseTranspose_entry]
  exact and_congr ⟨fun h i j hij => h j i hij, fun h i j hij => h j i hij⟩ Iff.rfl

theorem isDiag_inv_val {g : GeneralLinear n K} (hg : Matrix.IsDiag g.val) :
    Matrix.IsDiag (g⁻¹).val := by
  obtain ⟨d, rfl⟩ := BruhatNormalForm.exists_diagonalUnits_of_isDiag hg
  rw [← map_inv]
  exact BruhatNormalForm.isDiag_diagonalUnits _

theorem isDiag_inverseTranspose_iff (g : GeneralLinear n K) :
    Matrix.IsDiag (inverseTranspose n K g).val ↔ Matrix.IsDiag g.val := by
  rw [inverseTranspose_coe, Matrix.isDiag_transpose_iff]
  refine ⟨fun h => ?_, isDiag_inv_val⟩
  simpa only [inv_inv] using isDiag_inv_val h

theorem inverseTranspose_of_isDiag {g : GeneralLinear n K} (hg : Matrix.IsDiag g.val) :
    inverseTranspose n K g = g⁻¹ := by
  apply Units.ext
  rw [inverseTranspose_coe]
  exact (isDiag_inv_val hg).isSymm

/-- Conjugation by a monomial matrix `d π_σ` is conjugation by `π_σ⁻¹` up to a diagonal
conjugation, for any subgroup normalized by the diagonal matrices. -/
theorem monomial_conj_mem_iff {H : Subgroup (GeneralLinear n K)}
    (hH : ∀ (e : Fin n → Kˣ) (g : GeneralLinear n K), g ∈ H →
      Iwasawa.diagonalUnits e * g * (Iwasawa.diagonalUnits e)⁻¹ ∈ H)
    (d : Fin n → Kˣ) (σ : Equiv.Perm (Fin n)) (g : GeneralLinear n K) :
    (Iwasawa.diagonalUnits d * permutation n K σ)⁻¹ * g *
        (Iwasawa.diagonalUnits d * permutation n K σ) ∈ H ↔
      permutation n K σ⁻¹ * g * (permutation n K σ⁻¹)⁻¹ ∈ H := by
  have hp : permutation n K σ⁻¹ = (permutation n K σ)⁻¹ := map_inv _ _
  have hm : BruhatNormalForm.IsMonomial (permutation n K σ⁻¹) :=
    ⟨σ⁻¹, 1, by rw [map_one, one_mul]⟩
  obtain ⟨e, he⟩ := BruhatNormalForm.exists_diagonalUnits_of_isDiag
    (BruhatNormalForm.isDiag_monomial_conj hm (BruhatNormalForm.isDiag_diagonalUnits d))
  rw [hp] at he ⊢
  have key : (Iwasawa.diagonalUnits d * permutation n K σ)⁻¹ * g *
        (Iwasawa.diagonalUnits d * permutation n K σ) =
      (Iwasawa.diagonalUnits e)⁻¹ *
        ((permutation n K σ)⁻¹ * g * (permutation n K σ)⁻¹⁻¹) * Iwasawa.diagonalUnits e := by
    rw [← he]
    group
  rw [key]
  constructor
  · intro h
    have h' := hH e _ h
    rwa [show Iwasawa.diagonalUnits e * ((Iwasawa.diagonalUnits e)⁻¹ *
        ((permutation n K σ)⁻¹ * g * (permutation n K σ)⁻¹⁻¹) * Iwasawa.diagonalUnits e) *
        (Iwasawa.diagonalUnits e)⁻¹ =
        (permutation n K σ)⁻¹ * g * (permutation n K σ)⁻¹⁻¹ by group] at h'
  · intro h
    have h' := hH e⁻¹ _ h
    rwa [map_inv, inv_inv] at h'

end InverseTranspose

end Langlands.GeneralLinear

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open Langlands.Group.RelativeWeyl
open Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm

universe u v w

/-- If an automorphism `θ` inverts a self-centralizing subgroup `M`, then `x⁻¹ θ(x) ∈ M` for
every `x` normalizing `M`. -/
theorem inv_mul_map_mem_of_inverts {G : Type*} [Group G] {M : Subgroup G} (θ : G ≃* G)
    (hθinv : ∀ m ∈ M, θ m = m⁻¹)
    (hcent : ∀ c ∈ Subgroup.centralizer (M : Set G), c ∈ M) {x : G} (hx : x ∈ normalizer M) :
    x⁻¹ * θ x ∈ M := by
  apply hcent
  rw [Subgroup.mem_centralizer_iff]
  intro t ht
  have hs : x * t⁻¹ * x⁻¹ ∈ M := (Subgroup.mem_normalizer_iff.mp hx _).mp (inv_mem ht)
  have h1 : θ (x * t⁻¹ * x⁻¹) = (x * t⁻¹ * x⁻¹)⁻¹ := hθinv _ hs
  have h2 : θ t⁻¹ = t := by rw [hθinv _ (inv_mem ht), inv_inv]
  rw [map_mul, map_mul, h2, map_inv] at h1
  calc t * (x⁻¹ * θ x) = x⁻¹ * (x * t * x⁻¹) * θ x := by group
    _ = x⁻¹ * (θ x * t * (θ x)⁻¹) * θ x := by rw [h1]; group
    _ = x⁻¹ * θ x * t := by group

namespace BorelData

namespace MatrixModel

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G} {n : ℕ} {S : Type v}
  {L : S → Type w} [∀ s, Field (L s)]

/-- **Cell decomposition of `U`.** For `x` normalizing `M`, if the factors in `∏_s GL_n(L_s)`
of the factorizations `u = a b` of elements `u ∈ U` with `a ∈ U ∩ x U x⁻¹` and
`b ∈ U ∩ x Ū x⁻¹` (read in the model) come from `G`, then `(a, v) ↦ a v⁻¹` is a
homeomorphism `(U ∩ x U x⁻¹) × (U ∩ x Ū x⁻¹) ≃ U`. -/
theorem exists_cellDecomposition [IsTopologicalGroup G] [∀ s, TopologicalSpace (L s)]
    [∀ s, IsTopologicalDivisionRing (L s)] [∀ s, T2Space (L s)] (X : B.MatrixModel n L)
    (hX : Topology.IsEmbedding X.toHom)
    (hop : ∀ g, g ∈ B.opposite ↔ X.toHom g ∈ piLower n L)
    (hfac : ∀ x ∈ normalizer B.borel.M, ∀ u ∈ B.borel.U, ∀ a b : (∀ s, GeneralLinear n (L s)),
      a ∈ piUpper n L → (X.toHom x)⁻¹ * a * X.toHom x ∈ piUpper n L →
      b ∈ piUpper n L → (X.toHom x)⁻¹ * b * X.toHom x ∈ piLower n L →
      X.toHom u = a * b → ∃ g, X.toHom g = a)
    (x : normalizer B.borel.M) :
    ∃ e : B.cellRadical x × conjInter B.borel.U B.opposite x ≃ₜ B.borel.U,
      ∀ p, (e p : G) = p.1 * (p.2 : G)⁻¹ := by
  classical
  have hmon := X.isPiMonomial_of_mem_normalizer x.2
  choose σ d hσd using fun s => hmon s
  choose E hE using fun s => upperUnipotentFactorization (L s) n (σ s)⁻¹
  have hconjs : ∀ (g : G) (s : S),
      X.toHom ((x : G)⁻¹ * g * x) s = (X.toHom x s)⁻¹ * X.toHom g s * X.toHom x s := by
    intro g s
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply]
  have hplus : ∀ (s : S) (y : GeneralLinear n (L s)),
      (X.toHom x s)⁻¹ * y * X.toHom x s ∈ upperUnipotent n (L s) ↔
        permutation n (L s) (σ s)⁻¹ * y * (permutation n (L s) (σ s)⁻¹)⁻¹ ∈
          upperUnipotent n (L s) := by
    intro s y
    rw [hσd s]
    exact monomial_conj_mem_iff (fun e g hg => diagonalUnits_conj_mem_upperUnipotent e hg) _ _ _
  have hminus : ∀ (s : S) (y : GeneralLinear n (L s)),
      (X.toHom x s)⁻¹ * y * X.toHom x s ∈ lowerUnipotent n (L s) ↔
        permutation n (L s) (σ s)⁻¹ * y * (permutation n (L s) (σ s)⁻¹)⁻¹ ∈
          lowerUnipotent n (L s) := by
    intro s y
    rw [hσd s]
    exact monomial_conj_mem_iff (fun e g hg => diagonalUnits_conj_mem_lowerUnipotent e hg) _ _ _
  have hcell : ∀ g : G, g ∈ B.cellRadical x ↔
      ∀ s, X.toHom g s ∈ permutationUnipotentPlus n (L s) (σ s)⁻¹ := by
    intro g
    rw [B.mem_cellRadical, X.mem_U_iff, X.mem_U_iff, Subgroup.mem_pi, Subgroup.mem_pi]
    constructor
    · rintro ⟨h1, h2⟩ s
      refine (mem_permutationUnipotentPlus_iff _ _ _ _).mpr ⟨h1 s trivial, (hplus s _).mp ?_⟩
      have h3 := h2 s trivial
      rwa [hconjs] at h3
    · intro h
      refine ⟨fun s _ => ((mem_permutationUnipotentPlus_iff _ _ _ _).mp (h s)).1,
        fun s _ => ?_⟩
      rw [hconjs]
      exact (hplus s _).mpr ((mem_permutationUnipotentPlus_iff _ _ _ _).mp (h s)).2
  have hconjInter : ∀ g : G, g ∈ conjInter B.borel.U B.opposite x ↔
      ∀ s, X.toHom g s ∈ permutationUnipotentMinus n (L s) (σ s)⁻¹ := by
    intro g
    rw [mem_conjInter, X.mem_U_iff, hop, Subgroup.mem_pi, Subgroup.mem_pi]
    constructor
    · rintro ⟨h1, h2⟩ s
      refine (mem_permutationUnipotentMinus_iff _ _ _ _).mpr ⟨h1 s trivial, (hminus s _).mp ?_⟩
      have h3 := h2 s trivial
      rwa [hconjs] at h3
    · intro h
      refine ⟨fun s _ => ((mem_permutationUnipotentMinus_iff _ _ _ _).mp (h s)).1,
        fun s _ => ?_⟩
      rw [hconjs]
      exact (hminus s _).mpr ((mem_permutationUnipotentMinus_iff _ _ _ _).mp (h s)).2
  -- the factors of an element of `U`
  have hUs : ∀ (u : B.borel.U) (s : S), X.toHom u s ∈ upperUnipotent n (L s) :=
    fun u s => (Subgroup.mem_pi _).mp ((X.mem_U_iff u).mp u.2) s trivial
  let fac : B.borel.U → ∀ s : S, permutationUnipotentPlus n (L s) (σ s)⁻¹ ×
      permutationUnipotentMinus n (L s) (σ s)⁻¹ := fun u s => (E s).symm ⟨X.toHom u s, hUs u s⟩
  have hprod : ∀ (u : B.borel.U) (s : S),
      X.toHom u s = ((fac u s).1 : GeneralLinear n (L s)) * (fac u s).2 := by
    intro u s
    have h := hE s (fac u s)
    rw [show E s (fac u s) = ⟨X.toHom u s, hUs u s⟩ from (E s).apply_symm_apply _] at h
    exact h
  have hfac' : ∀ u : B.borel.U, ∃ g : G,
      X.toHom g = fun s => ((fac u s).1 : GeneralLinear n (L s)) := by
    intro u
    refine hfac x x.2 u u.2 (fun s => ((fac u s).1 : GeneralLinear n (L s)))
      (fun s => ((fac u s).2 : GeneralLinear n (L s))) ?_ ?_ ?_ ?_ ?_
    · exact (Subgroup.mem_pi _).mpr fun s _ =>
        ((mem_permutationUnipotentPlus_iff _ _ _ _).mp (fac u s).1.2).1
    · refine (Subgroup.mem_pi _).mpr fun s _ => ?_
      simp only [Pi.mul_apply, Pi.inv_apply]
      exact (hplus s _).mpr ((mem_permutationUnipotentPlus_iff _ _ _ _).mp (fac u s).1.2).2
    · exact (Subgroup.mem_pi _).mpr fun s _ =>
        ((mem_permutationUnipotentMinus_iff _ _ _ _).mp (fac u s).2.2).1
    · refine (Subgroup.mem_pi _).mpr fun s _ => ?_
      simp only [Pi.mul_apply, Pi.inv_apply]
      exact (hminus s _).mpr ((mem_permutationUnipotentMinus_iff _ _ _ _).mp (fac u s).2.2).2
    · funext s
      exact hprod u s
  choose aG haG using hfac'
  have hA : ∀ u : B.borel.U, aG u ∈ B.cellRadical x := fun u =>
    (hcell _).mpr fun s => by rw [haG u]; exact (fac u s).1.2
  have hV : ∀ u : B.borel.U, (u : G)⁻¹ * aG u ∈ conjInter B.borel.U B.opposite x := by
    intro u
    refine (hconjInter _).mpr fun s => ?_
    have h : X.toHom ((u : G)⁻¹ * aG u) s = ((fac u s).2 : GeneralLinear n (L s))⁻¹ := by
      rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, haG u, hprod u s]
      group
    rw [h]
    exact inv_mem (fac u s).2.2
  -- uniqueness of the factorization
  have huniq : ∀ (u : B.borel.U) (a v : G), a ∈ B.cellRadical x →
      v ∈ conjInter B.borel.U B.opposite x → (u : G) = a * v⁻¹ → aG u = a := by
    intro u a v ha hv huav
    apply X.injective
    rw [haG u]
    funext s
    have hs : fac u s = (⟨X.toHom a s, (hcell a).mp ha s⟩,
        ⟨(X.toHom v s)⁻¹, inv_mem ((hconjInter v).mp hv s)⟩) := by
      change (E s).symm _ = _
      rw [Homeomorph.symm_apply_eq]
      apply Subtype.ext
      rw [hE s]
      simp only [huav, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply]
    rw [hs]
  let mulInv : B.cellRadical x × conjInter B.borel.U B.opposite x → B.borel.U := fun p =>
    ⟨(p.1 : G) * (p.2 : G)⁻¹, mul_mem ((B.mem_cellRadical _ _).mp p.1.2).1
      (inv_mem ((mem_conjInter _ _ _ _).mp p.2.2).1)⟩
  have hcontA : Continuous fun u : B.borel.U => aG u := by
    rw [hX.continuous_iff]
    have h : (X.toHom ∘ fun u : B.borel.U => aG u) =
        fun u s => ((fac u s).1 : GeneralLinear n (L s)) := funext fun u => haG u
    rw [h]
    refine continuous_pi fun s => ?_
    exact continuous_subtype_val.comp (continuous_fst.comp ((E s).symm.continuous.comp
      (Continuous.subtype_mk ((continuous_apply s).comp
        (hX.continuous.comp continuous_subtype_val)) _)))
  refine ⟨{ toFun := mulInv
            invFun := fun u => (⟨aG u, hA u⟩, ⟨(u : G)⁻¹ * aG u, hV u⟩)
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun p => rfl⟩
  · intro p
    have h := huniq (mulInv p) p.1 p.2 p.1.2 p.2.2 rfl
    refine Prod.ext (Subtype.ext h) (Subtype.ext ?_)
    change ((mulInv p : G))⁻¹ * aG (mulInv p) = p.2
    rw [h]
    change ((p.1 : G) * (p.2 : G)⁻¹)⁻¹ * p.1 = p.2
    group
  · intro u
    apply Subtype.ext
    change aG u * ((u : G)⁻¹ * aG u)⁻¹ = u
    group
  · exact Continuous.subtype_mk
      (((continuous_subtype_val (p := fun g : G => g ∈ B.cellRadical x)).comp
        continuous_fst).mul
      ((continuous_subtype_val
        (p := fun g : G => g ∈ conjInter B.borel.U B.opposite x)).comp continuous_snd).inv) _
  · exact (Continuous.subtype_mk hcontA _).prodMk
      (Continuous.subtype_mk
        ((continuous_subtype_val (p := fun g : G => g ∈ B.borel.U)).inv.mul hcontA) _)

/-- **Jacquet modules from an inverse-transpose automorphism.** Let `X` be a matrix model of
the Borel data `B` whose realization is a topological embedding, with the opposite subgroup
the preimage of the lower unipotent elements. Suppose that an automorphism `θ` of the
topological group `G` acts componentwise as the inverse transpose, and that the factors of the
factorizations of elements of `U` along the Bruhat cells come from `G`. If `U` is a limit of
compact subgroups and the projection onto `M` is continuous, then the Jacquet module of every
unramified principal series has a filtration with graded pieces `δ_B^{1/2} χ^w`. -/
theorem jacquetStatement_of_inverseTranspose [NonarchimedeanGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [SigmaCompactSpace G]
    [CompactSpace (Induction.LeftQuotient B.borel.P)] [Finite S]
    [∀ s, TopologicalSpace (L s)] [∀ s, IsTopologicalDivisionRing (L s)] [∀ s, T2Space (L s)]
    (X : B.MatrixModel n L) (hX : Topology.IsEmbedding X.toHom)
    (hop : ∀ g, g ∈ B.opposite ↔ X.toHom g ∈ piLower n L)
    (θ : G ≃ₜ* G) (hθ : ∀ g s, X.toHom (θ g) s = inverseTranspose n (L s) (X.toHom g s))
    (hfac : ∀ x ∈ normalizer B.borel.M, ∀ u ∈ B.borel.U, ∀ a b : (∀ s, GeneralLinear n (L s)),
      a ∈ piUpper n L → (X.toHom x)⁻¹ * a * X.toHom x ∈ piUpper n L →
      b ∈ piUpper n L → (X.toHom x)⁻¹ * b * X.toHom x ∈ piLower n L →
      X.toHom u = a * b → ∃ g, X.toHom g = a)
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hproj : Continuous B.decomposition.projection) :
    B.JacquetStatement := by
  have hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G) := by
    intro m hm
    rw [Subgroup.mem_normalizer_iff]
    intro h
    rw [hop, hop, Subgroup.mem_pi, Subgroup.mem_pi]
    refine forall_congr' fun s => imp_congr_right fun _ => ?_
    obtain ⟨a, ha⟩ := X.exists_diagonalUnits hm s
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, ha]
    constructor
    · exact diagonalUnits_conj_mem_lowerUnipotent a
    · intro h'
      have h'' := diagonalUnits_conj_mem_lowerUnipotent a⁻¹ h'
      rw [map_inv, inv_inv] at h''
      convert h'' using 1
      group
  have hθU : ∀ g, g ∈ B.opposite ↔ θ g ∈ B.borel.U := by
    intro g
    rw [hop, X.mem_U_iff, Subgroup.mem_pi, Subgroup.mem_pi]
    simp only [hθ, inverseTranspose_mem_upperUnipotent_iff]
  have hθop : ∀ g, g ∈ B.borel.U ↔ θ g ∈ B.opposite := by
    intro g
    rw [hop, X.mem_U_iff, Subgroup.mem_pi, Subgroup.mem_pi]
    simp only [hθ, inverseTranspose_mem_lowerUnipotent_iff]
  have hθM : ∀ g, g ∈ B.borel.M ↔ θ g ∈ B.borel.M := by
    intro g
    rw [X.mem_M_iff, X.mem_M_iff]
    simp only [hθ, isDiag_inverseTranspose_iff]
  have hθinv : ∀ m ∈ B.borel.M, θ m = m⁻¹ := by
    intro m hm
    apply X.injective
    funext s
    rw [hθ, inverseTranspose_of_isDiag ((X.mem_M_iff m).mp hm s), map_inv, Pi.inv_apply]
  have hθx : ∀ x ∈ normalizer B.borel.M, x⁻¹ * θ x ∈ B.borel.M := fun x hx =>
    inv_mul_map_mem_of_inverts θ.toMulEquiv hθinv (fun c hc => X.mem_M_of_mem_centralizer hc) hx
  exact jacquetStatement_of_matrixModel X hlim hproj fun x l =>
    B.modulus_mul_leviConj_eq_cellModulus_sq hMop
      (Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ _ hlim)
      (X.exists_cellDecomposition hX hop hfac) θ hθU hθop hθM hθinv hθx x l

end MatrixModel

end BorelData

end Langlands.BaseChange.Unitary.PrincipalSeries
