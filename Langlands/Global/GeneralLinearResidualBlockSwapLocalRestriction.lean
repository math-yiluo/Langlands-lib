import Langlands.Global.Factors.CuspidalPairLocalHeckeOrbit
import Langlands.Global.Factors.CuspidalPairEisensteinPadicLocalSlice
import Langlands.Global.GeneralLinearResidualTwoBlockLocalSpectrum
import Langlands.Representation.RankinSelberg.TwoBlockDeformationNonvanishing

/-! # Local parabolic restriction of a twisted two-block section -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open NumberField Automorphic AdelicBlockParabolic AdelicBlockDeterminantCharacter
open CuspidalPairEisenstein CuspidalPairEisenstein.Oneplace CuspidalPairEisenstein.ArchimedeanJacquet
open Langlands.GeneralLinear Langlands.RankinSelberg Langlands.RankinSelberg.TwoBlockDeformation
open Langlands.GodementJacquet.TwoBlock PrimitiveAdelicHeight

universe u
variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}
local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "D" => succBlockShape (twoBlockDegrees r t) (twoBlockDegrees_sum r t)

theorem twoBlockShape_eq (r t : ℕ) :
    succBlockShape (twoBlockDegrees r t) (twoBlockDegrees_sum r t) = blockShape r t := by
  have he : (fun i => twoBlockDegrees r t i + 1) = ![r + 1, t + 1] := by
    funext i
    fin_cases i <;> rfl
  unfold succBlockShape blockShape BlockShape.rankCast Shahidi.twoBlocks
  congr 1

variable (v : FinitePlace F)
local notation "K" => FiniteCompletion F v

theorem adelicAt_twoBlockLevi (L : (D).Levi K) :
    adelicAt F N v ((D).leviEmbedding K L) =
      (B).leviEmbedding (Adeles F) (localLevi F r t v (L 0) (L 1)) := by
  refine Eq.trans ?_ (blockAt_blockSum (r := r) (t := t) v (L 0) (L 1))
  apply congrArg (adelicAt F N v)
  apply Units.ext
  rw [leviEmbedding_val]
  rfl

variable [CompactSpace (AdeleQuotient F)] {T : CuspidalOperatorRealization F r}
  {T' : CuspidalOperatorRealization F t} {φ : AdelicGL F (r + t + 2) → ℂ}

/-- The factor left after removing the local Levi character and half modulus. -/
def blockSwapLocalCoefficient (s : ℂ) (M : FullLevi F (blockShape r t))
    (p : FullLevi F (blockShape r t) → ℂ) (a : FiniteLocalGL F (r + 1) v)
    (d : FiniteLocalGL F (t + 1) v) : ℂ :=
  levFactor s M * p (M * localLevi F r t v a d)

private theorem twisted_mul_radical (hφ : IsSection T T' φ) (s : ℂ)
    (M : FullLevi F (blockShape r t)) (u : AdelicGL F N)
    (hu : u ∈ (B).unipotentSubgroup (Adeles F)) (g : AdelicGL F N) :
    twisted φ s ((B).leviEmbedding (Adeles F) M * (u * g)) =
      twisted φ s ((B).leviEmbedding (Adeles F) M * g) := by
  let m := (B).leviEmbedding (Adeles F) M
  have he : m * (u * g) = (m * u * m⁻¹) * (m * g) := by group
  exact (congrArg (twisted φ s) he).trans
    (twisted_unipotent_mul hφ s _ (levi_conj_mem M u hu) _)

private theorem twisted_parabolicPoint (hφ : IsSection T T' φ) (s : ℂ)
    (M : FullLevi F (blockShape r t)) (L : (D).Levi K)
    (x : Matrix (Fin (r + 1)) (Fin (t + 1)) K) (g : AdelicGL F N) :
    twisted φ s ((B).leviEmbedding (Adeles F) M *
      (adelicAt F N v (parabolicPoint (twoBlockDegrees_sum r t) (L,x)) * g)) =
    twisted φ s ((B).leviEmbedding (Adeles F) (M * localLevi F r t v (L 0) (L 1)) * g) := by
  have hu := upperRadical_mem_unipotentSubgroup (twoBlockDegrees_sum r t) K x
  rw [twoBlockShape_eq] at hu
  rw [parabolicPoint, adelicAt_mul, adelicAt_twoBlockLevi, mul_assoc, ← mul_assoc, ← map_mul]
  exact twisted_mul_radical hφ s _ _ (adelicAt_mem_unipotentSubgroup _ v hu) g

variable {S : Finset (FinitePlace F)}

/-- Factor the local parabolic restriction at a base point trivial at `v`. The same
compact slice and Levi base point work for every local parabolic argument. -/
theorem exists_blockSwapLocalCoefficient (hφ : IsSection T T' φ)
    (hS : IsSphericalSectionOutside T T' S φ) (s : ℂ) (g : AdelicGL F N)
    (hg : comp F N v g = 1) :
    ∃ (M : FullLevi F B), ∃ p ∈ sphericalPairSpan T T' S,
      ∀ (L : (D).Levi K) (x : Matrix (Fin (r + 1)) (Fin (t + 1)) K),
        twisted φ s (g * adelicAt F N v (parabolicPoint (twoBlockDegrees_sum r t) (L,x))) =
          levFactor s (localLevi F r t v (L 0) (L 1)) *
            blockSwapLocalCoefficient v s M p (L 0) (L 1) := by
  obtain ⟨b, k, _, hk, rfl⟩ := exists_parabolic_compact_away v g hg
  let M := (B).leviProjection (Adeles F) b
  let p := normalizedLeviRestriction F r t (fun h => φ (h * k.val))
  refine ⟨M, p, hS.2 k, fun L x => ?_⟩
  have he (m : FullLevi F B) : twisted φ s ((B).leviEmbedding (Adeles F) m * k.val) =
      levFactor s m * p m := by
    change twisted φ s _ = levFactor s m * (((leviHalfCharacter F B m : ℂˣ) : ℂ)⁻¹ *
      φ ((B).leviEmbedding (Adeles F) m * k.val))
    rw [twisted, heightPower_levi_mul s m k.val k.property, levFactor]
    have hne : ((leviHalfCharacter F B m : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    field_simp
  rw [mul_assoc, (commute_adelicAt v hk _).eq, parabolic_eq_unipotent_mul_levi b,
    mul_assoc, twisted_unipotent_mul hφ s _ (unipotentPart_mem b), twisted_parabolicPoint v hφ,
    he, levFactor_mul, blockSwapLocalCoefficient, mul_assoc, mul_left_comm]

open Langlands.Unramified CompletionPadic
universe w w'

theorem blockSwapLocalCoefficient_hecke {p : FullLevi F (blockShape r t) → ℂ}
    (hp : p ∈ sphericalPairSpan T T' S) (hv : v ∉ S)
    (P : CuspidalSpectralPresentation.{u,w} T) (Q : CuspidalSpectralPresentation.{u,w'} (dualRealization T'))
    (hI : (P.localComponent v).IsIrreducible) (hA : (P.localComponent v).IsAdmissible)
    (hP : v ∉ P.exceptional)
    (hI' : (Q.localComponent v).IsIrreducible) (hA' : (Q.localComponent v).IsAdmissible)
    (hQ : v ∉ Q.exceptional) (s : ℂ) (M : FullLevi F (blockShape r t)) :
    (∀ d, IsSphericalHeckeEigenfunction (padicField v) r (P.spectralSystem.eigenvalues v hP)
      (fun a => blockSwapLocalCoefficient v s M p a d)) ∧
    (∀ a, IsSphericalHeckeEigenfunction (padicField v) t (Q.spectralSystem.eigenvalues v hQ)
      (blockSwapLocalCoefficient v s M p a)) := by
  let g : AdelicGL F (r + 1) := M (0 : Fin 2)
  let g' : AdelicGL F (t + 1) := M (1 : Fin 2)
  have he (a : FiniteLocalGL F (r + 1) v) (d : FiniteLocalGL F (t + 1) v) :
      M * localLevi F r t v a d = leviOf
        (g * adelicAt F _ v a) (g' * adelicAt F _ v d) := by
    funext i
    fin_cases i <;> rfl
  unfold blockSwapLocalCoefficient
  simp only [he]
  exact sphericalPairSpan_localHecke hp hv P Q hI hA hP hI' hA' hQ
    (M (0 : Fin 2)) (M (1 : Fin 2)) (levFactor s M)

end Langlands.Global.GeneralLinearResidual
