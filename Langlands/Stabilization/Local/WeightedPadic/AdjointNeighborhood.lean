import Langlands.Stabilization.Local.WeightedPadic.AdjointCentralizer
import Langlands.Stabilization.Local.WeightedPadic.AdjointOpenness
import Langlands.Stabilization.Local.WeightedPadic.AdjointSelector
import Langlands.Endoscopy.Weighted.SemisimpleLieOrbit

/-! # Clopen saturated neighborhoods for adjoint descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry Function Topology Filter Polynomial
open scoped CategoryTheory.MonObj Matrix
namespace Langlands.Stabilization.Local.WeightedPadic.AdjointDescent
open GroupScheme Endoscopy Endoscopy.Weighted.RationalLie LieKernel.RegularCartan
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie Endoscopy.LieKernel.Instances
open LieAlgebra MulAction HarmonicAnalysis.UnitConjugation

set_option maxRecDepth 7000
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false

private lemma closed_on {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {D : Set X} {r : X → Y} (hD : IsClosed D) (hr : ContinuousOn r D)
    {C : Set Y} (hC : IsClosed C) : IsClosed (D ∩ r ⁻¹' C) :=
  hD.inter_preimage_val_iff.mp (hC.preimage hr.domRestrict)

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]

attribute [local instance] lieT2 lieLc lieTd cont

section
variable {n : ℕ} (ρ : MatrixRepresentation G (Fin n)) (hi : Injective (ρ.kernelDifferential F))
local notation "M" => Matrix (Fin n) (Fin n) F

include hi in
private lemma select_lie (x s : Space G) (hs : s.toMul = Lie.semisimpleKernel G x.toMul)
    (hn : ¬ IsNilpotent (ad F (Space G) x)) :
    let d := ρ.kernelDifferential F
    ∃ (D : Set (Space G)) (r : Space G → M), IsClopen D ∧ x ∈ D ∧ r x = d s ∧
      ContinuousOn r D ∧ Stable (rationalPoints G) D ∧
      (∀ (g : rationalPoints G) y z, r y = d z → r (g • y) = d (g • z)) ∧
      (∀ y, ∃ q : F[X], aeval (d y) q = r y) ∧
      (∀ᶠ b in 𝓝 (d s), Commute (d s) b → (∃ a ∈ D, r a = b) → d s = b) ∧
      ∀ b : M, Commute (d s) (d s * b - b * d s) → Commute (d s) b := by
  intro d
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hconj (g : rationalPoints G) (y : Space G) :
      d (g • y) = conjugationHomeomorph (ρ.rationalMatrix g) (d y) := by
    rw [show d (g • y) = _ from LieKernel.WeylConcrete.kernelDifferential_smul ρ g y, map_inv]
    rfl
  have hdim : 0 < Module.finrank F M := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨d x,fun he => hn ?_⟩
    have hx : x = 0 := hi (he.trans (map_zero d).symm)
    rw [hx,map_zero]
    exact ⟨1,pow_one _⟩
  have hj : Matrix.toLin' (d s) = Langlands.LinearAlgebra.jordanSemisimplePart (Matrix.toLin' (d x)) := by
    change Matrix.toLin' (ρ.tangentMatrix F s.toMul) = _
    rw [hs]
    exact MatrixRepresentation.tangentMatrix_semisimpleKernel ρ x.toMul
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  obtain ⟨V,r,hV,hx,hrx,hr,hvc,hrc,hq,hrig,hd⟩ := selector (d x) (d s) hdim hj
  have hd' : Continuous d := IsModuleTopology.continuous_of_linearMap d
  refine ⟨d ⁻¹' V,r ∘ d,hV.preimage hd',hx,hrx,hr.comp hd'.continuousOn (fun _ h => h),
    ?_,?_,fun y => hq (d y),?_,hd⟩
  · intro g y hy
    change d (g • y) ∈ V
    rw [hconj]
    exact hvc _ _ hy
  · intro g y z hy
    change r (d y) = d z at hy
    change r (d (g • y)) = _
    rw [hconj,hrc,hy,hconj]
  · filter_upwards [hrig] with b hb
    rintro h ⟨a,ha,he⟩
    exact hb h ⟨d a,ha,he⟩

include hi in
private lemma closed_image (s : Space G) (hs : Lie.IsSemisimpleElement G s.toMul)
    (hG : IsConnectedReductive G) :
    IsClosed (ρ.kernelDifferential F '' orbit (rationalPoints G) s) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := hG.smooth
  have hc := closed_orbit_semisimple_local s hs
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have hd : IsClosedEmbedding (ρ.kernelDifferential F) :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact hd.isClosedMap _ hc
end

/-- The slice inside the centralizer and its saturation are both clopen.
Two slice points can only be conjugate by a point of the centralizer. -/
lemma neighborhood (hG : IsConnectedReductive G) (x : Space G)
    (hn : ¬ IsNilpotent (ad F (Space G) x)) (s : Space G)
    (hs : s.toMul = Lie.semisimpleKernel G x.toMul) (j : H ⟶ G)
    (hj : IsClosedSubgroup j) (hc : (Lie.elementCentralizer G s.toMul).IsRepresentedBy j) :
    let i := Lie.targetMapLinear j F
    ∃ (U : Set (Space H)) (Ω : Set (Space G)), IsClopen U ∧ Stable (rationalPoints H) U ∧
      IsClopen Ω ∧ Stable (rationalPoints G) Ω ∧ x ∈ Ω ∧
      Set.range (fun p : rationalPoints G × U => p.1 • i p.2.val) = Ω ∧
      IsOpenMap (fun p : rationalPoints G × U => p.1 • i p.2.val) ∧
      ∀ (g : rationalPoints G) (u v : U), g • i u.val = i v.val → ∃ h, rationalPoints.map j h = g := by
  intro i
  have : Mono j.hom.hom := hj.mono_overHom
  have hi : Injective i := Lie.targetMapLinear_injective j F
  have hi' : Continuous i := IsModuleTopology.continuous_of_linearMap i
  have hrange : i.range = LinearMap.ker (ad F (Space G) s) := by
    apply SetLike.ext
    intro y
    exact mem_range_iff_lie_eq_zero s j hc y
  have hsy (y) : ⁅s,i y⁆ = 0 := (mem_range_iff_lie_eq_zero s j hc _).mp ⟨y,rfl⟩
  obtain ⟨n,ρ,hd⟩ := Lie.exists_injective_kernelDifferential (G := G)
  let d := ρ.kernelDifferential F
  obtain ⟨D,r,hD,hx,hrx,hr,hst,he,hq,hrig,hdis⟩ := select_lie ρ hd x s hs hn
  have hbr (a b : Space G) : d ⁅a,b⁆ = d a * d b - d b * d a :=
    ρ.kernelDifferential_commutator F a b
  have heq (a b : Space G) : ⁅a,b⁆ = 0 ↔ Commute (d a) (d b) := by
    rw [← hd.eq_iff, show ρ.kernelDifferential (CommRingCat.of F) = d from rfl, hbr, map_zero,
      sub_eq_zero]
    rfl
  have hdis' : Disjoint (LinearMap.ker (ad F (Space G) s)) (LinearMap.range (ad F (Space G) s)) := by
    rw [Submodule.disjoint_def]
    rintro _ h ⟨z,rfl⟩
    have h' := (heq s ⁅s,z⁆).mp (LinearMap.mem_ker.mp h)
    rw [hbr] at h'
    exact (heq s z).mpr (hdis (d z) h')
  have hcomm (a : Space G) : Commute (d a) (r a) := by
    obtain ⟨q,hq'⟩ := hq a
    rw [← hq']
    exact commute_eval (Commute.refl (d a)) q
  let U := i ⁻¹' (D ∩ r ⁻¹' {d s})
  have hu (y) : y ∈ U ↔ i y ∈ D ∧ r (i y) = d s := Iff.rfl
  have hop : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨hm,he'⟩ := (hu y).mp hy
    have ht : Tendsto (fun z => r (i z)) (𝓝 y) (𝓝 (d s)) := by
      rw [← he']
      exact ((hr.continuousAt (hD.2.mem_nhds hm)).comp hi'.continuousAt).tendsto
    filter_upwards [ht.eventually hrig, (hD.2.preimage hi').mem_nhds (show y ∈ i ⁻¹' D from hm)] with z hz hz'
    apply (hu z).mpr
    refine ⟨hz', (hz ?_ ⟨i z,hz',rfl⟩).symm⟩
    obtain ⟨q,hq'⟩ := hq (i z)
    rw [← hq']
    exact commute_eval ((heq s _).mp (hsy z)) q
  have ho := open_lie_slice i hi U hop (by
    intro y hy
    rw [hrange]
    apply transverse _ _ (hsy y) hdis'
    intro z hz
    have hc' := ((heq (i y) z).mp (LinearMap.mem_ker.mp hz)).symm
    obtain ⟨q,hq'⟩ := hq (i y)
    apply LinearMap.mem_ker.mpr
    apply (heq s z).mpr
    rw [← ((hu y).mp hy).2, ← hq']
    exact (commute_eval hc' q).symm)
  let Ω := D ∩ r ⁻¹' (d '' orbit (rationalPoints G) s)
  have hw (y) : y ∈ Ω ↔ y ∈ D ∧ ∃ g : rationalPoints G, r y = d (g • s) := by
    constructor
    · rintro ⟨hy,z,hz,hz'⟩
      obtain ⟨g,rfl⟩ := mem_orbit_iff.mp hz
      exact ⟨hy,g,hz'.symm⟩
    · rintro ⟨hy,g,hg⟩
      exact ⟨hy,_,mem_orbit_iff.mpr ⟨g,rfl⟩,hg.symm⟩
  have hstable : Stable (rationalPoints G) Ω := by
    intro k y hy
    obtain ⟨hdy,g,hg⟩ := (hw y).mp hy
    exact (hw _).mpr ⟨hst _ _ hdy,k*g,by rw [mul_smul]; exact he k _ _ hg⟩
  have hr' : Set.range (fun p : rationalPoints G × U => p.1 • i p.2.val) = Ω := by
    ext y
    constructor
    · rintro ⟨⟨g,u⟩,rfl⟩
      obtain ⟨hm,he'⟩ := (hu u.val).mp u.property
      exact hstable g _ ((hw _).mpr ⟨hm,1,by rwa [one_smul]⟩)
    · intro hy
      obtain ⟨hdy,g,hg⟩ := (hw y).mp hy
      have he' : r (g⁻¹ • y) = d s := by simpa only [inv_smul_smul] using he g⁻¹ _ _ hg
      have hc' := hcomm (g⁻¹ • y)
      rw [he'] at hc'
      obtain ⟨z,hz⟩ := (mem_range_iff_lie_eq_zero s j hc _).mpr ((heq s _).mpr hc'.symm)
      change i z = _ at hz
      have hz' : z ∈ U := (hu z).mpr (by rw [hz]; exact ⟨hst _ _ hdy,he'⟩)
      exact ⟨(g,⟨z,hz'⟩),show g • i z = y by rw [hz,smul_inv_smul]⟩
  have hss : Lie.IsSemisimpleElement G s.toMul := by
    rw [hs]; exact Lie.isSemisimpleElement_semisimpleKernel _ _
  refine ⟨U,Ω,⟨(closed_on hD.1 hr isClosed_singleton).preimage hi',hop⟩,?_,
    ⟨closed_on hD.1 hr (closed_image ρ hd s hss hG),hr' ▸ ho.isOpen_range⟩,hstable,
    (hw x).mpr ⟨hx,1,by rwa [one_smul]⟩,hr',ho,?_⟩
  · intro h y hy
    obtain ⟨hm,he'⟩ := (hu y).mp hy
    apply (hu _).mpr
    have hfix : rationalPoints.map j h • s = s := (fixes_iff hc _).mpr ⟨h,rfl⟩
    rw [show i (h • y) = rationalPoints.map j h • i y from equivariant j h y]
    exact ⟨hst _ _ hm,(he _ _ _ he').trans (congrArg d hfix)⟩
  · intro g u v h
    apply (fixes_iff hc g).mp
    apply hd
    exact (he g _ _ ((hu u.val).mp u.property).2).symm.trans
      ((congrArg r h).trans ((hu v.val).mp v.property).2)

end Langlands.Stabilization.Local.WeightedPadic.AdjointDescent
