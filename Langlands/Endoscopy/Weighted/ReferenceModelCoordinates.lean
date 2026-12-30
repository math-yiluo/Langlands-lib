import Langlands.Endoscopy.Weighted.ReferenceIntegralTransport
import Langlands.Galois.Local.ResidueProjectionIntegers

/-! # Integral rank one maps and the adjoint reference subgroup -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Classical MatrixGroups
namespace Langlands.Endoscopy.Weighted.WeylCup.WordPair.IntegralChart
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois.Separable
open Principal groupCohomology IsWeilProjection AbsoluteTorus
open Langlands.AlgebraicGeometry.PointTopology
set_option maxHeartbeats 220000
set_option maxRecDepth 6500

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝒟" => (integralClosure 𝒪[F] (SeparableClosure F))

/-- The coordinate algebra on a set of parameters obtained from a family of points. -/
def coordinates {H : GroupScheme (Spec (CommRingCat.of F))}
    (L : IntegralModel ↥𝒪[F] F H) {S : Type*} (f : S → H.affinePoints 𝔸) :
    Subalgebra 𝒟 (S → Ω) :=
  Algebra.adjoin 𝒟 (Set.range fun a : AffineCoordinateRing ↥𝒪[F] L.group.X =>
    fun s => H.affinePointEvaluation 𝔸 (f s) (L.genericCoordinate a))

variable (F) in
private def boundedAt {S : Type*} (s : S) : Subalgebra 𝒟 (S → Ω) where
  carrier := {f | f s ∈ 𝒟}
  add_mem' := fun ha hb => (𝒟).add_mem ha hb
  mul_mem' := fun ha hb => (𝒟).mul_mem ha hb
  zero_mem' := (𝒟).zero_mem
  one_mem' := (𝒟).one_mem
  algebraMap_mem' a := a.property

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem integral_iff {H : GroupScheme (Spec (CommRingCat.of F))}
    (L : IntegralModel ↥𝒪[F] F H) {S : Type*} (f : S → H.affinePoints 𝔸) (s : S) :
    L.HasIntegralCoordinates Ω (f s) ↔ coordinates L f ≤ boundedAt F s := by
  rw [coordinates, Algebra.adjoin_le_iff]
  constructor
  · rintro h _ ⟨a,rfl⟩
    exact h a
  · exact fun h a => h ⟨a,rfl⟩

private theorem integral_val (x : Ω) : x ∈ 𝒟 ↔ sepClosureValuation F x ≤ 1 :=
  LocalGalois.SepClosed.isIntegral_iff_mem_closureIntegers F Ω x

/-- Matrix entry functions on the rank one group. -/
def entries : Subalgebra 𝒟 (SL(2,Ω) → Ω) :=
  Algebra.adjoin 𝒟 (Set.range fun ij : Fin 2 × Fin 2 => fun g : SL(2,Ω) => g.val ij.1 ij.2)

def upper (t : Ω) : SL(2,Ω) :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Polynomiality over the integral closure on the rank one group, and
recovery of the upper parameter in the restricted coordinate algebra. -/
structure RootMap {H : GroupScheme (Spec (CommRingCat.of F))}
    (L : IntegralModel ↥𝒪[F] F H) (f : SL(2,Ω) → H.affinePoints 𝔸) : Prop where
  polynomial : coordinates L f ≤ entries (F := F)
  parameter : (fun t : Ω => t) ∈ coordinates L (fun t => f (upper t))

namespace RootMap
variable {H : GroupScheme (Spec (CommRingCat.of F))} {L : IntegralModel ↥𝒪[F] F H}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem integral {ρ : SL(2,Ω) → H.affinePoints 𝔸} (r : RootMap L ρ)
    (g : SL(2,Ω)) (h : ∀ i j, g.val i j ∈ 𝒟) : L.HasIntegralCoordinates Ω (ρ g) := by
  refine (integral_iff L ρ g).mpr (r.polynomial.trans ?_)
  rw [entries, Algebra.adjoin_le_iff]
  rintro _ ⟨ij,rfl⟩
  exact h ij.1 ij.2

theorem diagonal {ρ : SL(2,Ω) → H.affinePoints 𝔸} (r : RootMap L ρ)
    (t : Ωˣ) (ht : t ∈ integralUnits F) :
    L.HasIntegralCoordinates Ω (ρ (FoldedLift.diagonal t)) := by
  have h : t.val ∈ 𝒟 := (integral_val _).mpr (le_of_eq ht)
  have k : (t⁻¹).val ∈ 𝒟 := (integral_val _).mpr (le_of_eq ((integralUnits F).inv_mem ht))
  refine r.integral (FoldedLift.diagonal t) ?_
  intro i j
  fin_cases i <;> fin_cases j
  · exact h
  · exact (𝒟).zero_mem
  · exact (𝒟).zero_mem
  · exact k

theorem upper_iff {ρ : SL(2,Ω) → H.affinePoints 𝔸} (r : RootMap L ρ)
    (t : Ω) : L.HasIntegralCoordinates Ω (ρ (upper t)) ↔ sepClosureValuation F t ≤ 1 := by
  rw [← integral_val t]
  constructor
  · intro h
    exact (integral_iff L (fun z => ρ (upper z)) t).mp h r.parameter
  · intro h
    refine r.integral (upper t) ?_
    intro i j
    fin_cases i <;> fin_cases j
    · exact (𝒟).one_mem
    · exact h
    · exact (𝒟).zero_mem
    · exact (𝒟).one_mem

end RootMap

variable {T : Type} [CommGroup T] {w : T →* ℂˣ}
  {χ : w.ker →* (SeparableClosure F)ˣ →* (SeparableClosure F)ˣ}
  {I M N : Type} [AddCommGroup M] [AddCommGroup N]
  {Q : RootDatum I M N} {W : Type} [Group W] [MulDistribMulAction W (SeparableClosure F)ˣ]
  {ι₀ : H2 (Rep.ofMulDistribMulAction W (SeparableClosure F)ˣ) →+ Additive ℂˣ}
  {P : WordPair.{0,0,0,0,0,0,0,0,0,0} W (SeparableClosure F)ˣ ι₀}
  {p : W →* Gal(SeparableClosure F/F)} {C : PeriodChart Q P.E χ} {b : Q.Base}

set_option maxHeartbeats 1600000

/-- Model data on the covering group. The twist lifts on points with
integral coordinate polynomials. The origin has an integral lift. -/
structure BasedModel (p : W →* Gal(SeparableClosure F/F)) (C : PeriodChart Q P.E χ)
    (b : Q.Base) (ρ : b.flip.support → SL(2,Ω) →* P.geom.J) where
  H : GroupScheme (Spec (CommRingCat.of F))
  red : IsConnectedReductive H
  level : IntegralModel ↥𝒪[F] F H
  good : IsReductive level.group
  e : P.geom.J ≃* H.affinePoints 𝔸
  action : ∀ i g, e (P.geom.σ i • g) = p i • e g
  pinned : ExtendsTorus level (e.toMonoidHom.comp P.geom.j).range
  source : ExtendsTorus level ((e.toMonoidHom.comp P.geom.j).range.map
    (MulAut.conj (e P.geom.g)⁻¹).toMonoidHom)
  kernel : P.geom.π.ker ≤ P.geom.j.range
  roots : ∀ i, RootMap level (fun g => e (ρ i g))
  conjugate : ∀ i u t, P.geom.j u * ρ i (upper t) * (P.geom.j u)⁻¹ =
    ρ i (upper ((C.geo.root i.val (C.g.π u)).val * t))
  lift : P.geom.J → P.geom.J
  twist : ∀ g, P.geom.π (lift g) = P.geom.θ (P.geom.π g)
  polynomial : coordinates level (fun g => e (lift g)) ≤ coordinates level e
  origin : ∃ g, P.geom.π g = P.geom.s ∧ level.HasIntegralCoordinates Ω (e g)

namespace BasedModel
variable {ρ : b.flip.support → Matrix.SpecialLinearGroup (Fin 2) (SeparableClosure F) →* P.geom.J}
  (B : BasedModel p C b ρ)

/-- Pull back the image of the geometric integral points of the model. -/
def points : Subgroup P.geom.J :=
  (B.level.subalgebraPointMap Ω 𝒟).range.comap
    ((B.level.modelPointEquiv Ω).toMonoidHom.comp B.e.toMonoidHom)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem (g : P.geom.J) : g ∈ B.points ↔ B.level.HasIntegralCoordinates Ω (B.e g) := by
  have := B.good.isAffineHom
  have := isAffine_of_isAffineHom B.level.group.X.hom
  constructor
  · rintro ⟨x,hx⟩
    exact fun a => B.level.mem_of_affinePointMap_eq Ω 𝒟 (B.e g) x hx a
  · intro hg
    exact B.level.exists_affinePointMap_eq_of_mem Ω 𝒟 (B.e g) hg

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem twisted (g : P.geom.J) (hg : g ∈ B.points) : B.lift g ∈ B.points := by
  rw [B.mem] at hg ⊢
  exact (integral_iff B.level (fun a => B.e (B.lift a)) g).mpr
    (B.polynomial.trans ((integral_iff B.level B.e g).mp hg))

variable (diag : ∀ i t, ρ i (FoldedLift.diagonal t) = P.geom.j (C.geo.coroot i.val t))
  (proj : ∀ i : b.flip.support, ∀ t, P.geom.ad (C.g.π (C.geo.coroot i.val t)) =
    P.geom.π (P.geom.j (C.geo.coroot i.val t)))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include proj in
private theorem project (u : P.U) : P.geom.ad (C.g.π u) = P.geom.π (P.geom.j u) :=
  C.g.simple_ext_hom b.flip (f := P.geom.ad.comp C.g.π) (g := P.geom.π.comp P.geom.j) proj u

variable [Fintype I]
include diag proj

/-- The adjugate of the Cartan matrix bounds the orders of all simple
coroot coordinates in the kernel, so each is a unit. -/
theorem kernel_le : P.geom.π.ker ≤ B.points := by
  intro g hg
  obtain ⟨u,rfl⟩ := B.kernel hg
  have hu : C.g.π u = 1 := by
    apply P.geom.ad_inj
    rw [project proj,map_one]
    exact hg
  obtain ⟨t,rfl⟩ := C.g.simple_surjective b.flip u
  let A := simplePairing b.flip
  have he : matrixPower A t = 1 := by
    funext j
    rw [← C.g.project_simple b.flip,hu,map_one,Pi.one_apply]
  have ht (i : b.flip.support) : t i ∈ integralUnits F := by
    have hi : matrixPower A.adjugate (matrixPower A t) i = 1 := by
      rw [he]
      simp [matrixPower]
    rw [matrixPower_mul,Matrix.adjugate_mul,matrixPower_smul] at hi
    have h : (t i) ^ A.det.natAbs = 1 := by
      cases hdet : A.det with
      | ofNat n => simpa [hdet] using hi
      | negSucc n => simpa [hdet] using congrArg Inv.inv hi
    have hv := congrArg (fun x : Ωˣ => sepClosureValuation F x.val) h
    simp only [Units.val_pow_eq_pow_val,map_pow,Units.val_one,map_one] at hv
    exact (pow_eq_one_iff_of_nonneg zero_le (Int.natAbs_ne_zero.mpr (simplePairing_det b.flip))).mp hv
  rw [simpleProduct_apply]
  change (∏ i : b.flip.support, C.geo.coroot i.val (t i)) ∈ B.points.comap P.geom.j
  refine Subgroup.prod_mem _ fun i _ => ?_
  rw [Subgroup.mem_comap,← diag,B.mem]
  exact (B.roots i).diagonal _ (ht i)

theorem projected_iff (g : P.geom.J) :
    P.geom.π g ∈ B.points.map P.geom.π ↔ B.level.HasIntegralCoordinates Ω (B.e g) := by
  rw [← B.mem]
  constructor
  · rintro ⟨k,hk,he⟩
    have hh : k⁻¹ * g ∈ P.geom.π.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
    simpa using B.points.mul_mem hk (B.kernel_le diag proj hh)
  · exact fun h => Subgroup.mem_map.mpr ⟨g,h,rfl⟩

variable [CharZero F]

/-- The adjoint integral chart obtained by projection. -/
def chart : IntegralChart C b where
  K := B.points.map P.geom.π
  root i t := P.geom.π (ρ i (upper t))
  mem i t := (B.projected_iff diag proj _).trans ((B.roots i).upper_iff t)
  scale i v t := by
    obtain ⟨u,rfl⟩ := C.g.surjective_units b.flip v
    rw [project proj,← map_inv,← map_mul,← map_mul]
    exact congrArg P.geom.π (B.conjugate i u t)
  proj := project proj
  twist := by
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨_,B.twisted g hg,B.twist g⟩
  origin := by
    obtain ⟨g,he,hg⟩ := B.origin
    exact ⟨g,(B.mem g).mpr hg,he⟩

def model : (B.chart diag proj).Model p where
  H := B.H
  red := B.red
  level := B.level
  good := B.good
  e := B.e
  action := B.action
  integral := B.projected_iff diag proj
  pinned := B.pinned
  source := B.source

end BasedModel
end Langlands.Endoscopy.Weighted.WeylCup.WordPair.IntegralChart
