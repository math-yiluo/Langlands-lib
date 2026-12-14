import Langlands.Shimura.Unitary.HarrisClozelLevelCharacter
import Langlands.Shimura.Satake.CartanSatake

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.HarrisClozel
open LevelHecke SatakeAlgebra KottwitzLocal

variable {G H : Type*} [Group G] [Group H] {K : Subgroup G} {L : Subgroup H}
  (e : G ≃* H) (he : ∀ g, g ∈ K ↔ e g ∈ L)

private def cosetTransport : G ⧸ K ≃ H ⧸ L :=
  Quotient.congr e.toEquiv fun g h => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, he, map_mul, map_inv]
    rfl

private theorem transport_smul (x : G) (q : G ⧸ K) :
    cosetTransport e he (x • q) = e x • cosetTransport e he q := by
  induction q using QuotientGroup.induction_on with
  | H g => exact congrArg (QuotientGroup.mk (s := L)) (map_mul e x g)

private def pull (a : LevelHeckeAlgebra ℚ L) : LevelHeckeAlgebra ℚ K :=
  ⟨Finsupp.equivMapDomain (cosetTransport e he).symm a.1,
    (Representation.mem_invariants _ _).mpr fun k => by
      ext q
      obtain ⟨x, rfl⟩ : ∃ x, q = (k : G) • x := ⟨(k : G)⁻¹ • q, (smul_inv_smul _ _).symm⟩
      change Finsupp.mapDomain (fun t : G ⧸ K => (k : G) • t) _ ((k : G) • x) = _
      rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective (k : G))]
      change heckeFun a (cosetTransport e he x) = heckeFun a (cosetTransport e he ((k : G) • x))
      rw [transport_smul, heckeFun_smul a ((he _).mp k.2)]⟩

private theorem pull_apply (a : LevelHeckeAlgebra ℚ L) (q : G ⧸ K) :
    (pull e he a).1 q = a.1 (cosetTransport e he q) := rfl

private theorem convolution_value {M : Type*} [Group M] {N : Subgroup M}
    (a b : LevelHeckeAlgebra ℚ N) (z : M ⧸ N) :
    (a * b).1 z = a.1.sum (fun q x => x * b.1 (q.out⁻¹ • z)) :=
  heckeMul_apply N N N a b z

private theorem pull_mul (a b : LevelHeckeAlgebra ℚ L) :
    pull e he (a * b) = pull e he a * pull e he b := by
  apply Subtype.ext
  apply Finsupp.ext
  intro z
  rw [pull_apply, convolution_value, convolution_value, Finsupp.sum, Finsupp.sum]
  symm
  refine Finset.sum_equiv (cosetTransport e he) ?_ ?_
  · intro q
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, pull_apply]
  · intro q _
    rw [pull_apply, pull_apply, transport_smul, map_inv]
    congr 1
    have ht : (e q.out : H ⧸ L) = cosetTransport e he q :=
      congrArg (cosetTransport e he) (QuotientGroup.out_eq' q)
    rw [← ht]
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul L (e q.out)
    rw [hk, mul_inv_rev, mul_smul]
    exact (heckeFun_smul b (L.inv_mem k.2) _).symm

/-- Pull rational Hecke functions back along a group isomorphism identifying the levels. -/
def levelPullback : LevelHeckeAlgebra ℚ L ≃+* LevelHeckeAlgebra ℚ K where
  toFun := pull e he
  invFun := pull e.symm (fun h => by rw [he, e.apply_symm_apply])
  left_inv a := by
    apply Subtype.ext
    apply Finsupp.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | H g => exact congrArg (fun t : H => a.1 (t : H ⧸ L)) (e.apply_symm_apply g)
  right_inv a := by
    apply Subtype.ext
    apply Finsupp.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | H g => exact congrArg (fun t : G => a.1 (t : G ⧸ K)) (e.symm_apply_apply g)
  map_add' _ _ := by apply Subtype.ext; apply Finsupp.ext; intro; rfl
  map_mul' := pull_mul e he

theorem levelPullback_apply (a : LevelHeckeAlgebra ℚ L) (g : G) :
    (levelPullback e he a).1 (g : G ⧸ K) = a.1 (e g : H ⧸ L) := rfl

theorem levelPullback_complex (a : LevelHeckeAlgebra ℚ L) (g : G) :
    complexHeckeFunction (levelPullback e he a) g = complexHeckeFunction a (e g) := rfl

variable [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]

theorem levelPullback_inv (J : CompactOpenLevel G) (M : CompactOpenLevel H)
    (h : ∀ g, g ∈ J.subgroup ↔ e g ∈ M.subgroup) (a : LevelHeckeAlgebra ℚ M.subgroup) :
    levelPullback e h (heckeInversion ℚ M a) = heckeInversion ℚ J (levelPullback e h a) := by
  apply Subtype.ext
  apply Finsupp.ext
  intro q
  induction q using QuotientGroup.induction_on with
  | H g => rw [levelPullback_apply, heckeInversion_apply, heckeInversion_apply,
      levelPullback_apply, map_inv]

section Character
open MeasureTheory Langlands.Hecke

variable {X Y : Type} [Group X] [Group Y] [TopologicalSpace X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X]
  (s : X ≃* Y) (J : OpenSubgroup X) (hJ : IsCompact (J : Set X))
  {N : Subgroup Y} (hs : ∀ g, g ∈ J.toSubgroup ↔ s g ∈ N)
  (m : Measure X) [m.IsHaarMeasure]

local notation "C" => HeckeAlgebra.Corner m J hJ

/-- Evaluate a corner character on rational tests in another chart. -/
def chartCharacter (χ : C →ₐ[ℂ] ℂ) : LevelHeckeAlgebra ℚ N →+* ℂ :=
  (rationalCharacter J hJ m χ).comp (levelPullback s hs).toRingHom

theorem chartCharacter_injective : Function.Injective (chartCharacter s J hJ hs m) := by
  intro χ ψ h
  apply rationalCharacter_injective J hJ m
  apply RingHom.ext
  intro a
  obtain ⟨b, rfl⟩ := (levelPullback s hs).surjective a
  exact DFunLike.congr_fun h b

theorem chartCharacter_inv [TopologicalSpace Y] [IsTopologicalGroup Y]
    (M : CompactOpenLevel Y) (h : ∀ g, g ∈ J.toSubgroup ↔ s g ∈ M.subgroup)
    (χ : C →ₐ[ℂ] ℂ) (hχ : ∀ a, χ (star a) = starRingEnd ℂ (χ a))
    (a : LevelHeckeAlgebra ℚ M.subgroup) :
    chartCharacter s J hJ h m χ (heckeInversion ℚ M a) =
      starRingEnd ℂ (chartCharacter s J hJ h m χ a) := by
  change rationalCharacter J hJ m χ (levelPullback s h (heckeInversion ℚ M a)) = _
  rw [levelPullback_inv s ⟨J, hJ⟩ M h]
  exact rationalCharacter_inv J hJ m χ hχ _

theorem chartCharacter_integrated [T2Space X] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (χ : C →ₐ[ℂ] ℂ) (ρ : Representation ℂ X V) (hρ : IsSmooth ρ)
    (hχ : ∀ (f : C) (x : fixedVectors ρ J.toSubgroup),
      cornerAction m ρ hρ J hJ f x = χ f • x) (a : LevelHeckeAlgebra ℚ N) :
    integratedAction m ρ hρ (rationalTest J hJ (levelPullback s hs a)) =
      chartCharacter s J hJ hs m χ a • integratedAction m ρ hρ (TestFunction.subgroupIndicator J hJ) :=
  rationalCharacter_integrated J hJ m χ ρ hρ hχ _

end Character
end Langlands.Shimura.HarrisClozel
