import Langlands.Global.ArthurSiegelReductionProof
import Langlands.Global.ArthurSiegelPartitionProof
import Langlands.Global.ArthurSiegelCoveringProof
import Langlands.Global.AdelicRelativeTruncationTorusTranslateDecay
import Langlands.Global.ArthurTruncationRay

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.Global.ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "H" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G
local notation "Δ" => simpleRelativeRoots i ν
local notation "S" => simpleFinset ν hG hi
local notation "H₀" => height hi hK hρ
local notation "B" => parabolicRationalImage (Standard.parabolicHom i ν ∅)

/-- All translates deep in the positive chamber have the height of one rational translate. -/
def CommonCuspHeight (c : ℝ) : Prop :=
  ∀ x : H, ∃ r ∈ Γ, ∀ δ ∈ Γ, (∀ β ∈ Δ, c < eval T β (H₀ (δ * x))) →
    H₀ (δ * x) = H₀ (r * x)

include hν hG in
/-- The bound is uniform over the entire quotient. -/
theorem exists_commonCuspHeight (Y : V T) (hY : ∀ β ∈ Δ, 0 < eval T β Y) :
    ∃ c : ℝ, CommonCuspHeight hi hK hρ c := by
  obtain ⟨C, T₀, hC, hcov⟩ := iwasawaSiegelCovering F G T i ν hG hi hν K hK hρ
  obtain ⟨a, ha⟩ := iwasawaSiegelReduction F G T i ν hG hi hν K hK hρ C T₀ hC
  have hS : (S : Set (characterLattice T)) = Δ := coe_simpleFinset hG hi
  obtain ⟨t, ht⟩ := ((S).finite_toSet.image (fun β => a / eval T β Y)).bddAbove
  let U := (t + 1) • Y
  have hu (β) (hβ : β ∈ Δ) : a < eval T β U := by
    dsimp only [U]
    rw [map_smul, smul_eq_mul]
    exact (div_lt_iff₀ (hY β hβ)).mp (lt_of_le_of_lt (ht ⟨β, hS.symm ▸ hβ, rfl⟩) (by linarith))
  obtain ⟨c, hc⟩ := ((S).finite_toSet.image (fun β => max (eval T β U) (eval T β T₀))).bddAbove
  refine ⟨c, fun x => ?_⟩
  have hx : x ∈ (parabolicRationalImage (Standard.parabolicHom i ν (S : Set (characterLattice T))) : Set H) *
      siegelSet hi hK hρ C S T₀ := by rw [hcov S (Finset.mem_powerset_self _)]; trivial
  obtain ⟨_, ⟨r, _, rfl⟩, y, hy, hxy⟩ := Set.mem_mul.mp hx
  change r.val * y = x at hxy
  subst x
  refine ⟨r.val⁻¹, (Γ).inv_mem r.property, ?_⟩
  rw [inv_mul_cancel_left]
  intro δ hδ hdeep
  have hbempty : parabolicRationalImage (Standard.parabolicHom i ν ((∅ : Finset (characterLattice T)) : Set (characterLattice T))) = B :=
    congrArg (fun J => parabolicRationalImage (Standard.parabolicHom i ν J)) Finset.coe_empty
  have hmin : δ * (r.val * y) ∈ (B : Set H) * siegelSet hi hK hρ C ∅ T₀ := by
    have hh := hcov ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))
    rw [hbempty] at hh
    rw [hh]; trivial
  obtain ⟨b, hb, z, hz, he⟩ := Set.mem_mul.mp hmin
  rw [← he, height_parabolicRationalImage_mul hi hK hρ hb] at hdeep ⊢
  have hboth (β) (hβ : β ∈ S) : eval T β U < eval T β (H₀ z) ∧ eval T β T₀ < eval T β (H₀ z) :=
    max_lt_iff.mp (lt_of_le_of_lt (hc ⟨β, hβ, rfl⟩) (hdeep β ((mem_simpleFinset hG hi).mp hβ)))
  have hz' : z ∈ siegelSet hi hK hρ C S T₀ :=
    mem_siegelSet_of_mem_of_pos hG hi hν hK hρ C hC hz fun β hβ _ => by
      rw [map_sub, sub_pos]; exact (hboth β hβ).2
  let d := (b⁻¹ * (δ * r.val))⁻¹
  have hd : d ∈ Γ := by
    obtain ⟨u, _, rfl⟩ := hb
    exact (Γ).inv_mem ((Γ).mul_mem ((Γ).inv_mem u.property) ((Γ).mul_mem hδ r.property))
  have hdz : d * z = y := by
    have hzy : z = (b⁻¹ * (δ * r.val)) * y := by rw [mul_assoc, mul_assoc, ← he, inv_mul_cancel_left]
    rw [hzy]; exact inv_mul_cancel_left _ _
  have hd' : d ∈ parabolicRationalImage (Standard.parabolicHom i ν (S : Set (characterLattice T))) := by
    rw [hS]; exact rationalSubgroup_le_parabolicRationalImage hG hi hν hd
  have hb' := ha U hu S (Finset.mem_powerset_self _) ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))
    z d hd' hz' (hdz.symm ▸ hy) fun β hβ _ => by rw [map_sub, sub_pos]; exact (hboth β hβ).1
  rw [hbempty] at hb'
  exact (height_parabolicRationalImage_mul hi hK hρ hb' z).symm.trans (congrArg H₀ hdz)

end Langlands.KazhdanPatterson.RankTwoMoments
