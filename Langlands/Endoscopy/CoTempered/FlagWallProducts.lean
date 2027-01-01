import Langlands.Endoscopy.CoTempered.FlagReflectedEntries
import Langlands.Endoscopy.CoTempered.FlagQuotients
import Langlands.Endoscopy.CoTempered.FlagGlue

/-! # Continuing scalar return identities on a single wall -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Filter _root_.Topology
universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {b : ℕ+} {k : ℕ}
local notation "Λ" => Parameters b k
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K M : Subgroup G} {V : Type r} [AddCommGroup V] [Module ℂ V]
  {S : Set (LeviParabolic M)} {π : Parameters b k → Representation ℂ M V}
  {P Q T : LeviParabolic M}

namespace MeromorphicPair

/-- The two common denominators multiply. The flat expansion of the
composite uses a dependent sum since the second lengths may vary. -/
theorem comp {I : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z))}
    {J : ∀ z, (Q.toParabolic.ind (π z)).IntertwiningMap (T.toParabolic.ind (π z))}
    (hJ : MeromorphicPair K Q T π J) (hI : MeromorphicPair K P Q π I) :
    MeromorphicPair K P T π (fun z => (J z).comp (I z)) := by
  obtain ⟨d,hd,nd,ed⟩ := hI
  obtain ⟨e,he,ne,ee⟩ := hJ
  have h : OffZeros (fun z => d z ≠ 0) := ⟨d,hd,nd,fun _ h => h⟩
  have h' : OffZeros (fun z => e z ≠ 0) := ⟨e,he,ne,fun _ h => h⟩
  obtain ⟨_,_,⟨x,hx⟩,ex⟩ := h'.and h
  refine ⟨e * d,he.mul hd,⟨x,mul_ne_zero (ex x hx).1 (ex x hx).2⟩,?_⟩
  intro f hf
  obtain ⟨n,a,u,ha,hu,eu⟩ := ed f hf
  choose m t v ht hv ev using fun i => ee (u i) (hu i)
  let ι := Σ i : Fin n, Fin (m i)
  let c := (Fintype.equivFin ι).symm
  refine ⟨_,fun i z => a (c i).1 z * t (c i).1 (c i).2 z,
    fun i => v (c i).1 (c i).2,fun i => (ha _).mul (ht _ _),fun i => hv _ _,?_⟩
  intro z hz
  obtain ⟨he',hd'⟩ := mul_ne_zero_iff.mp hz
  change (e z * d z) • J z (I z (f z)) = _
  rw [Equiv.sum_comp c (fun i : ι => (a i.1 z * t i.1 i.2 z) • v i.1 i.2 z),
    Fintype.sum_sigma, mul_smul, ← map_smul (J z), eu z hd', map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul (J z), smul_comm (e z) (a i z), ev i z he', Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm

theorem identity : MeromorphicPair K P P π
    (fun z => Representation.IntertwiningMap.id (P.toParabolic.ind (π z))) := by
  refine ⟨1,analyticOnNhd_const,⟨0,one_ne_zero⟩,?_⟩
  intro f hf
  refine ⟨1,fun _ _ => 1,fun _ => f,fun _ => analyticOnNhd_const,fun _ => hf,?_⟩
  intro z _
  simp

end MeromorphicPair

variable {J : ∀ z, SameLeviFamily M (π z)}
  {R : Parameters b k → LeviParabolic M → LeviParabolic M → ℂ}

/-- The raw round trip agrees with the prescribed scalar product on a
nonempty open set common to every source section. -/
def LocalReturn (P Q : LeviParabolic M) (π : Λ → Representation ℂ M V)
    (J : ∀ z, SameLeviFamily M (π z)) (R : Λ → LeviParabolic M → LeviParabolic M → ℂ) : Prop :=
  ∃ U : Set Λ, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U,
    ∀ x, J z Q P (J z P Q x) = (R z Q P * R z P Q) • x

/-- A scalar return on any nonempty open set persists off the zero set
of one entire function, uniformly in the source section. -/
theorem SourceQuotients.wallReturn (X : SourceQuotients K S π J R)
    (hp : P ∈ S) (hq : Q ∈ S) (iw : ∀ g : G, ∃ a ∈ P.P, ∃ t ∈ K, g = a * t)
    (flat : P.HasFlatExtensions K π)
    (prod : LocalReturn P Q π J R) :
    OffZeros (fun z => ∀ x, J z Q P (J z P Q x) = (R z Q P * R z P Q) • x) := by
  let I := fun z => (J z).normalize (R z)
  have fwd : MeromorphicPair K P Q π (fun z => I z P Q) := X.normalized P hp Q hq
  have rev : MeromorphicPair K Q P π (fun z => I z Q P) := X.normalized Q hq P hp
  have nz := (X.ratio P hp Q hq).nonzero.and (X.ratio Q hq P hp).nonzero
  obtain ⟨U,ho,hu,hU⟩ := prod
  obtain ⟨W,hw,dw,hW⟩ := nz.denseOpen
  obtain ⟨y,uy,wy⟩ := dense_iff_inter_open.mp dw U ho hu
  have eq : ∀ᶠ z in 𝓝 y, (I z Q P).comp (I z P Q) =
      Representation.IntertwiningMap.id (P.toParabolic.ind (π z)) := by
    filter_upwards [ho.mem_nhds uy,hw.mem_nhds wy] with z uz wz
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change (R z Q P)⁻¹ • J z Q P ((R z P Q)⁻¹ • J z P Q x) = x
    rw [map_smul,← mul_smul,← mul_inv]
    exact (inv_smul_eq_iff₀ (mul_ne_zero (hW z wz).2 (hW z wz).1)).mpr (hU z uz x)
  have h := (rev.comp fwd).agree MeromorphicPair.identity flat iw eq
  refine (h.and nz).imp ?_
  rintro z ⟨inv,hpq,hqp⟩ x
  have hv : (R z Q P)⁻¹ • J z Q P ((R z P Q)⁻¹ • J z P Q x) = x := DFunLike.congr_fun inv x
  rw [map_smul,← mul_smul,← mul_inv] at hv
  exact (inv_smul_eq_iff₀ (mul_ne_zero hqp hpq)).mp hv

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
