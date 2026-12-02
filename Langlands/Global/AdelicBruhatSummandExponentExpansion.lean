import Langlands.Global.AdelicEisensteinWeakBruhatConstantTerm
import Langlands.Global.AdelicEisensteinFamilyLinearity
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicConstantTermSplitComponent
import Langlands.Global.AdelicTemperedVanishingReduction
import Langlands.Global.CuspidalTestExpansion.PieceSeriesExponent
import Langlands.Global.AdelicAutomorphicExponentDecompositionProof
import Langlands.Global.CuspidalTestExpansion.PieceExponent
import Langlands.Global.AdelicBruhatFibreCombinatorics

/-! # Exponent expansions of the Bruhat summands with normalized source exponents

For standard Bruhat data `b` for `(P, J)`, a cell `w` and an automorphic exponent
decomposition of the constant term `φ_{P_w}` of `φ` along the source of the cell, with normalized
exponents `μ`, the summand of the cell is the sum of functions with polynomial orbits along `P_J`
with the affine labels `[w(μ + λ)]_J + ρ_J`: the slope `exponentSlope` of the cell at `λ` plus
its offset `exponentOffset` at the unnormalized exponent `μ + ρ_{P_w}`. Finite combinations
of these summands can be averaged by regrouping their constant terms over Bruhat fibres. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G}

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "Points" => AdelicGroupPoints F G

section Fibres

open Langlands.Group.RelativeWeylIndexing
open scoped Classical

variable [Fintype (relativeWeylGroup fam.i)] {I Q R : StandardIndex F G fam.i fam.ν}
  (bQ : fam.StandardBruhatConstantTermData I Q) (bR : fam.StandardBruhatConstantTermData I R)

/-- **Constant terms along `R` of combinations of Bruhat summands along `Q`.** If every function
`Φ x l` attached to an index `x` of `bQ` has an integrable constant-term integrand along `R` and
its constant term along `R` is the sum of the functions `Ψ s l` over the indices `s` of `bR` in
the double coset `W_Q x W_P`, then the constant term along `R` of
`∑_{x : p x} ∑_l β_l Φ x l` is `∑_l β_l ∑_{s : p (fibreIndex s)} Ψ s l`. -/
theorem constantTerm_sum_fibres {q : ℕ} (β : Fin q → ℂ) (Φ : bQ.Index → Fin q → Points → ℂ)
    (Ψ : bR.Index → Fin q → Points → ℂ)
    (hint : ∀ x l, fam.HasIntegrableConstantTerm R (Φ x l))
    (heq : ∀ x l, fam.constantTerm R (Φ x l) =
      ∑ s ∈ Finset.univ.filter (fun s : bR.Index => s.val ∈ doubleCoset bQ.system
        (fam.simpleRootsOfIndex Q) (fam.simpleRootsOfIndex I) x.val), Ψ s l)
    (p : bQ.Index → Prop) [DecidablePred p] :
    fam.constantTerm R (∑ x ∈ Finset.univ.filter p, ∑ l, β l • Φ x l) =
      ∑ l, β l • ∑ s ∈ Finset.univ.filter (fun s : bR.Index => p (bQ.fibreIndex bR s)), Ψ s l := by
  have hintx (x : bQ.Index) : fam.HasIntegrableConstantTerm R (∑ l, β l • Φ x l) := by
    intro g
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      MeasureTheory.integrable_finsetSum Finset.univ (fun l _ => (hint x l g).const_mul (β l))
  have houter := fam.constantTerm_finset_sum R (Finset.univ.filter p) (fun _ => 1)
    (fun x => ∑ l, β l • Φ x l) (fun x _ => hintx x)
  simp only [one_mul, ← Finset.sum_apply] at houter
  rw [houter]
  have hinner (x : bQ.Index) : fam.constantTerm R (∑ l, β l • Φ x l) =
      ∑ l, β l • ∑ s ∈ Finset.univ.filter (fun s : bR.Index => s.val ∈ doubleCoset bQ.system
        (fam.simpleRootsOfIndex Q) (fam.simpleRootsOfIndex I) x.val), Ψ s l := by
    calc
      _ = ∑ l, β l • fam.constantTerm R (Φ x l) := by
        simpa only [Finset.sum_fn, Pi.smul_apply, smul_eq_mul] using
          fam.constantTerm_finset_sum R Finset.univ β (Φ x) (fun l _ => hint x l)
      _ = _ := Finset.sum_congr rfl fun l _ => by rw [heq x l]
  rw [Finset.sum_congr rfl fun x _ => hinner x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.smul_sum, bQ.sum_fibres bR p]

end Fibres

/-- **An exponent decomposition with nonzero components and a common degree.** For a maximal
compact `K` with the Iwasawa property for the minimal standard parabolic and maximal compact
Levi pullbacks, every automorphic `ψ` on `U_Q(𝔸) M_Q(F) \ G(𝔸)` is a finite sum of nonzero
automorphic components with distinct normalized exponents `μ`, whose orbits `a ↦ c(μ)(a g)` along
`P_Q` are `a^{μ + ρ_Q}` times polynomials of degree at most a common `n`. This is the Library's
`automorphicExponentDecomposition`, with the zero components removed and the exponents
normalized by `ρ_Q`. -/
theorem exists_nonzero_isAutomorphicExponentDecomposition (K : Subgroup Points)
    (hKmax : IsMaximalCompactSubgroup F G K)
    (hK₀ : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K)
    (hKlevi : ∀ L : StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M L)
      (K.comap (map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom))
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho) (Q : StandardIndex F G fam.i fam.ν) (ψ : Points → ℂ)
    (hψ : fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q ψ) :
    ∃ (es : Finset (ComplexCharacterParameter F (fam.P Q)))
      (ec : ComplexCharacterParameter F (fam.P Q) → Points → ℂ) (n : ℕ),
      fam.IsAutomorphicExponentDecomposition hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q
        ψ es ec ∧ (∀ ex ∈ es, ec ex ≠ 0) ∧
      ∀ ex ∈ es, fam.HasPolynomialOrbit Q (ex + halfModulusParameter F (fam.P Q)) n (ec ex) := by
  classical
  obtain ⟨s, c, hsum, hc⟩ := automorphicExponentDecomposition F G fam K hKmax hK₀ hKlevi rho
    hsmooth hrho Q ψ hψ
  set ρ := halfModulusParameter F (fam.P Q) with hρ
  let t := s.filter (fun ey => c ey ≠ 0)
  have hdeg (ey : t) : ∃ n, fam.HasPolynomialOrbit Q ey.val n (c ey.val) :=
    (hc ey.val (Finset.mem_filter.mp ey.property).1).2.1
  choose nd hnd using hdeg
  have hinj : Set.InjOn (· - ρ) (t : Set (ComplexCharacterParameter F (fam.P Q))) :=
    fun x _ y _ hxy => sub_left_injective hxy
  refine ⟨t.image (· - ρ), fun ex => c (ex + ρ), Finset.univ.sup nd, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.sum_image hinj, hsum]
    simp only [sub_add_cancel]
    exact (Finset.sum_filter_ne_zero s).symm
  · intro ex hex
    obtain ⟨ey, hey, rfl⟩ := Finset.mem_image.mp hex
    simpa only [sub_add_cancel] using (hc ey (Finset.mem_filter.mp hey).1).1
  · intro ex hex
    obtain ⟨ey, hey, rfl⟩ := Finset.mem_image.mp hex
    rw [hasExponent_iff, ← hρ]
    simpa only [sub_add_cancel] using (hc ey (Finset.mem_filter.mp hey).1).2.1
  · intro ex hex
    obtain ⟨ey, hey, rfl⟩ := Finset.mem_image.mp hex
    simpa only [sub_add_cancel] using (Finset.mem_filter.mp hey).2
  · intro ex hex
    obtain ⟨ey, hey, rfl⟩ := Finset.mem_image.mp hex
    simp only [sub_add_cancel]
    exact (hnd ⟨ey, hey⟩).mono (Finset.le_sup (f := nd) (Finset.mem_univ _))

namespace StandardBruhatConstantTermData

variable {I J : StandardIndex F G fam.i fam.ν} (b : fam.StandardBruhatConstantTermData I J)

set_option maxHeartbeats 3000000 in
/-- **Exponent expansion of one Bruhat summand.** Let `φ` be automorphic on
`U_P(𝔸) M_P(F) \ G(𝔸)`, `w` a cell of the standard Bruhat data and `(es, ec)` an automorphic
exponent decomposition of the constant term of `φ` along the source `P_w` of the cell, with
normalized exponents `μ ∈ es` whose components have polynomial orbits of degree at most `n`.
At a parameter `λ` where the intertwining integrals of the cell are integrable and their
rational coset sums are summable, the summand of the cell is `∑_{μ ∈ es} terms μ` with
`terms μ` of polynomial orbit of degree at most `n` along `P_J` and label
`exponentSlope λ + exponentOffset (μ + ρ_{P_w})`. -/
theorem summand_exponentExpansion {K : Subgroup Points}
    (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho) (φ : Points → ℂ)
    (hφ : fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho I φ)
    (w : b.Index) (es : Finset (ComplexCharacterParameter F (fam.P (b.sourceIndex w))))
    (ec : ComplexCharacterParameter F (fam.P (b.sourceIndex w)) → Points → ℂ)
    (hdec : fam.IsAutomorphicExponentDecomposition hsmooth (K.comap (ofInfinite F G).toMonoidHom)
      rho (b.sourceIndex w) (fam.constantTerm (b.sourceIndex w) φ) es ec)
    (n : ℕ) (hn : ∀ ex ∈ es, fam.HasPolynomialOrbit (b.sourceIndex w)
      (ex + halfModulusParameter F (fam.P (b.sourceIndex w))) n (ec ex))
    (lam : ComplexCharacterParameter F (fam.P I))
    (hint : ∀ g, b.IntegrableIntertwining hKmin w φ lam g)
    (hsum : ∀ g, Summable (fun c : b.Cosets w => b.intertwiningValue hKmin w φ lam
      (((Quotient.out c : rationalImage F (fam.p J)) : Points) * g))) :
    ∃ terms : ComplexCharacterParameter F (fam.P (b.sourceIndex w)) → Points → ℂ,
      (∀ ex ∈ es, fam.HasPolynomialOrbit J
        ((b.piece w).exponentSlope (b.targetIndex_le w) (b.targetLeviRetraction w) lam +
          (b.piece w).exponentOffset (b.targetIndex_le w) (b.targetLeviRetraction w)
            (ex + halfModulusParameter F (fam.P (b.sourceIndex w)))) n (terms ex)) ∧
      b.summand hKmin w φ lam = ∑ ex ∈ es, terms ex := by
  classical
  let ρ := halfModulusParameter F (fam.P (b.sourceIndex w))
  let s' := es.image (· + ρ)
  let f : ComplexCharacterParameter F (fam.P (b.sourceIndex w)) → Points → ℂ := fun ey => ec (ey - ρ)
  have hinj : Set.InjOn (· + ρ) (es : Set (ComplexCharacterParameter F (fam.P (b.sourceIndex w)))) :=
    fun x _ y _ hxy => add_right_cancel hxy
  have hCT := constantTermAutomorphy F G fam (K.comap (ofInfinite F G).toMonoidHom) rho hsmooth hrho
    I (b.sourceIndex w) (b.sourceIndex_le w) φ hφ
  have hsplit : fam.constantTerm (b.sourceIndex w) φ = ∑ ey ∈ s', f ey := by
    rw [hdec.sum_eq, Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro ex _
    simp only [f, add_sub_cancel_right]
  have hcomp : ∀ ey ∈ s', Continuous (f ey) ∧
      IsLeftInvariantUnder F G (parabolicUnipotentImage F (fam.p (b.sourceIndex w))
        (fam.iU (b.sourceIndex w))) (f ey) ∧
      fam.HasPolynomialOrbit (b.sourceIndex w) ey n (f ey) := by
    intro ey hey
    obtain ⟨ex, hex, rfl⟩ := Finset.mem_image.mp hey
    have hfex : f (ex + ρ) = ec ex := by simp only [f, add_sub_cancel_right]
    rw [hfex]
    have hu := hdec.automorphic ex hex
    exact ⟨hu.2.1.1, fun x hx g => hu.1 x (Subgroup.mem_sup_left hx) g, hn ex hex⟩
  obtain ⟨terms, hterms, heq⟩ := (b.piece w).pieceSeries_exponentExpansion (b.sourceIwasawa hKmin w)
    (b.targetIndex_le w) (b.targetLeviRetraction w) (b.targetLeviRetraction_comp w) φ s' f n
    hCT.2.1.1 hCT.1 hsplit hcomp lam (fun y => hint y) hsum
  refine ⟨fun ex => terms (ex + ρ), fun ex hex => hterms (ex + ρ) (Finset.mem_image_of_mem _ hex), ?_⟩
  change (b.piece w).cosetSeries (b.sourceIwasawa hKmin w) φ lam = _
  rw [heq, Finset.sum_image hinj]

end StandardBruhatConstantTermData

end Langlands.Global.StandardParabolicFamily
