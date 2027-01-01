import Langlands.Stabilization.Local.WeightedPadic.SingularOrbitalReduction
import Langlands.HarmonicAnalysis.Distribution.SupportedRestriction
import Langlands.Endoscopy.LieKernel.OrbitalVariation
import Langlands.Endoscopy.LieKernel.CartanCompactnessProof
import Langlands.Endoscopy.LieKernel.RegularLocal
import Langlands.Endoscopy.LieKernel.OrbitalDilationProof
import Langlands.Endoscopy.LieKernel.RegularCartanConull
import Langlands.Endoscopy.LieKernel.OrbitalConvergence
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient

/-! # Transport of covariant distributions between nearby regular orbits -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology MulAction Set
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.WeightedPadic.SliceTopology
open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.LieKernel HarmonicAnalysis
open Distribution SchwartzBruhat Hecke.TestFunction
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie Endoscopy.LieKernel.Instances

set_option maxHeartbeats 1000000

section Transport
variable {Γ X : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [SigmaCompactSpace Γ] [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [MulAction Γ X] [ContinuousSMul Γ X]

private theorem quotient_orbit {x : X} (hx : IsClosed (orbit Γ x)) :
    IsQuotientMap (rangeFactorization (fun g : Γ => g • x)) := by
  have : LocallyCompactSpace (orbit Γ x) := hx.locallyCompactSpace
  have : ContinuousSMul Γ (orbit Γ x) := ⟨by
    apply Continuous.subtype_mk
    exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)⟩
  have ho : IsOpenMap (rangeFactorization (fun g : Γ => g • x)) :=
    isOpenMap_smul_of_sigmaCompact (⟨x,mem_orbit_self x⟩ : orbit Γ x)
  exact ho.isQuotientMap (continuous_id.smul continuous_const |>.subtype_mk _)
    rangeFactorization_surjective

private theorem move_map {x y : X} (hx : IsClosed (orbit Γ x))
    (he : stabilizer Γ x = stabilizer Γ y) :
    ∃ φ : orbit Γ x → orbit Γ y, Continuous φ ∧
      ∀ g : Γ, (φ ⟨g • x, g, rfl⟩).val = g • y := by
  let p := rangeFactorization fun g : Γ => g • x
  let q := rangeFactorization fun g : Γ => g • y
  choose r hr using (show Function.Surjective p from rangeFactorization_surjective)
  have h (g : Γ) : r (p g) • y = g • y := by
    have e : r (p g) • x = g • x := congrArg Subtype.val (hr (p g))
    have hs : g⁻¹ * r (p g) ∈ stabilizer Γ x := by
      rw [mem_stabilizer_iff, mul_smul, e, inv_smul_smul]
    rw [he, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at hs
    exact hs
  refine ⟨q ∘ r, (quotient_orbit hx).continuous_iff.mpr ?_, h⟩
  have eq : (q ∘ r) ∘ p = q := funext fun g => Subtype.ext (h g)
  suffices hh : Continuous ((q ∘ r) ∘ p) from hh
  rw [eq]
  exact (continuous_id.smul continuous_const).subtype_mk _

private theorem move_equiv {x y : X} (hx : IsClosed (orbit Γ x)) (hy : IsClosed (orbit Γ y))
    (he : stabilizer Γ x = stabilizer Γ y) :
    ∃ φ : orbit Γ x ≃ₜ orbit Γ y, ∀ g : Γ, (φ ⟨g • x, g, rfl⟩).val = g • y := by
  obtain ⟨f,hf,ef⟩ := move_map hx he
  obtain ⟨k,hk,ek⟩ := move_map hy he.symm
  refine ⟨⟨⟨f,k,?_,?_⟩,hf,hk⟩,ef⟩
  · rintro ⟨_,g,rfl⟩
    rw [show f ⟨g • x,g,rfl⟩ = ⟨g • y,g,rfl⟩ from Subtype.ext (ef g)]
    exact Subtype.ext (ek g)
  · rintro ⟨_,g,rfl⟩
    rw [show k ⟨g • y,g,rfl⟩ = ⟨g • x,g,rfl⟩ from Subtype.ext (ek g)]
    exact Subtype.ext (ef g)

/-- Move the orbit support without changing the character. -/
theorem move [TotallyDisconnectedSpace X] {x y : X} (hx : IsClosed (orbit Γ x))
    (hy : IsClosed (orbit Γ y)) (he : stabilizer Γ x = stabilizer Γ y)
    (χ : Γ →* ℂˣ) (S : Distribution X) (hs : S ∈ supportedOn (orbit Γ x))
    (hc : ∀ g : Γ, ∀ f h : SchwartzBruhat X, (∀ z, h z = f (g • z)) → S h = (χ g : ℂ) * S f) :
    ∃ T : Distribution X, T ∈ supportedOn (orbit Γ y) ∧
      (∀ g : Γ, ∀ f h : SchwartzBruhat X, (∀ z, h z = f (g • z)) → T h = (χ g : ℂ) * T f) ∧
      ∀ f : SchwartzBruhat X, (∀ g : Γ, f (g • y) = f (g • x)) → T f = S f := by
  obtain ⟨φ,hφ⟩ := move_equiv hx hy he
  let L := (closedPushforwardSupportedEquiv hx).symm ⟨S,hs⟩
  let T := closedPushforward hy (pushforward φ L)
  have match_test (f k : SchwartzBruhat X) (hm : ∀ g : Γ, f (g • y) = k (g • x)) : T f = S k := by
    have ht : pullback φ (restrictClosed hy f) = restrictClosed hx k := by
      ext ⟨_,g,rfl⟩
      change f (φ ⟨g • x,g,rfl⟩).val = k (g • x)
      rw [hφ, hm]
    change L (pullback φ (restrictClosed hy f)) = _
    rw [ht]
    exact closedPushforwardSupportedEquiv_symm_apply_restrictClosed hx ⟨S,hs⟩ k
  refine ⟨T,closedPushforward_mem_supportedOn hy _,?_,fun f => match_test f f⟩
  intro g f h hh
  obtain ⟨k,hk⟩ := closedRestrictionSurjective X _ hx (pullback φ (restrictClosed hy f))
  have hm (a : Γ) : f (a • y) = k (a • x) := by
    have h' := congrArg (fun u : SchwartzBruhat (orbit Γ x) => u ⟨a • x,a,rfl⟩) hk
    change k (a • x) = f (φ ⟨a • x,a,rfl⟩).val at h'
    rwa [hφ, eq_comm] at h'
  rw [match_test f k hm, ← hc g k (pullback (Homeomorph.smul g) k) (fun _ => rfl)]
  apply match_test
  intro a
  change h (a • y) = k (g • a • x)
  rw [hh, ← mul_smul, ← mul_smul, hm]

end Transport

open RationalLie (Space)
open Langlands.AlgebraicGeometry.PointTopology AdjointDescent
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The compactness argument for orbital variation gives equalities before integration. -/
private theorem eventually_match (hG : IsConnectedReductive G) {x : Space G}
    (hx : LieKernel.Regular G x) (f : SchwartzBruhat (Space G)) :
    ∀ᶠ y in 𝓝 x, y ∈ Cartan G x → ∀ g : rationalPoints G, f (g • y) = f (g • x) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have : ContinuousSMul (rationalPoints G) (Space G) := RationalLie.adjoint_continuous G
  obtain ⟨U, hU, hUK⟩ := CartanCompact.compactnessLemma G hG x hx
  obtain ⟨C, hC, hCK⟩ := hUK (tsupport f.val) f.hasCompactSupport.isCompact
  have hW := eventually_add_eq f.locallyConstant f.hasCompactSupport
  have hT : ∀ᶠ w in 𝓝 (0 : Space G), ∀ c ∈ C, ∀ z, f.val (z + c • w) = f.val z := by
    refine hC.eventually_forall_of_forall_eventually fun c _ => ?_
    have ht : Tendsto (fun z : Space G × rationalPoints G => z.2 • z.1)
        (𝓝 ((0 : Space G), c)) (𝓝 0) :=
      (continuous_snd.smul continuous_fst :
        Continuous fun z : Space G × rationalPoints G => z.2 • z.1).tendsto' _ _
        (show c • (0 : Space G) = 0 from (RationalLie.conjugation G c).map_zero)
    exact ht.eventually hW
  have hsub : Tendsto (fun y : Space G => y - x) (𝓝 x) (𝓝 0) :=
    (continuous_id.sub continuous_const : Continuous fun y : Space G => y - x).tendsto' _ _
      (sub_self x)
  filter_upwards [hU, RegularLocal.eventually_regular hG x hx, hsub.eventually hT]
    with y hy hr hf
  intro hyC g
  have htor := RegularCartan.torus_eq_of_regular hx ⟨y, hyC⟩ hr.1
  have key : ∀ c ∈ C, ∀ t ∈ torus G x, g = c * t → f (g • y) = f (g • x) := by
    intro c hc t ht he
    have hty : t • y = y := mem_stabilizer_iff.mp (htor.symm ▸ ht : t ∈ torus G y)
    have htx : t • x = x := mem_stabilizer_iff.mp ht
    rw [he, mul_smul, mul_smul, hty, htx]
    have hlin : c • y = c • x + c • (y - x) := by
      have h := (RationalLie.conjugation G c).map_add x (y - x)
      rw [add_sub_cancel] at h
      exact h
    rw [hlin]
    exact hf c hc (c • x)
  by_cases h1 : g • y ∈ tsupport f.val
  · obtain ⟨c, hc, t, ht, he⟩ := hCK ⟨y,hyC⟩ g hy h1
    exact key c hc t ht he
  · by_cases h2 : g • x ∈ tsupport f.val
    · obtain ⟨c, hc, t, ht, he⟩ := hCK ⟨x, self_mem_cartan x⟩ g (mem_of_mem_nhds hU) h2
      exact key c hc t ht he
    · exact (image_eq_zero_of_notMem_tsupport h1).trans
        (image_eq_zero_of_notMem_tsupport h2).symm

omit [CharZero F] in
theorem disconnected_lie (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] :
    TotallyDisconnectedSpace (Space G) := by
  have : TotallyDisconnectedSpace F := LocalField.nonarchimedeanLocalFieldTotallyDisconnected F
  exact (finiteDimensionalCoordinates F (Space G)).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

omit [CharZero F] in
theorem derived_closed (A : Datum F) :
    IsClosed (LieAlgebra.derivedSeries F (Space A.G) 1 : Set (Space A.G)) :=
  isClosed_submodule (LieAlgebra.derivedSeries F (Space A.G) 1).toSubmodule

open Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- A dense set of orbits on the full Lie algebra suffices for regular comparison
on its derived subalgebra. -/
theorem dense_comparison (M : SourceSpace F) (A : Datum F)
    (L : SchwartzBruhat (rationalPoints M.G) →ₗ[ℂ] SchwartzBruhat (Space A.G))
    (hd : Dense {x : Space A.G | ∀ T ∈ supportedOn (orbit (rationalPoints A.G) x),
      (∀ g : rationalPoints A.G, ∀ f h : SchwartzBruhat (Space A.G), (∀ z, h z = f (g • z)) →
        T h = (A.χ g : ℂ) * T f) →
      ∃ (p : SimultaneousTransfer.Regular M.α) (c : ℂ), T.comp L = c • M.D.normalized M.d p})
    (S : Distribution A.V) (hs : A.RegularForm S)
    (W : Finset (SchwartzBruhat (rationalPoints M.G))) :
    ∃ (p : SimultaneousTransfer.Regular M.α) (c : ℂ),
      ∀ f ∈ W, S (restrictClosed (derived_closed A) (L f)) = c * M.D.normalized M.d p f := by
  obtain ⟨hc,v,hv,a,hs⟩ := hs
  let x : Space A.G := a.val • v.val
  have hx : LieKernel.Regular A.G x := OrbitalDilation.regular_smul a.ne_zero hv
  have he : ∀ᶠ y in 𝓝 x, LieKernel.Regular A.G y ∧ ∀ f ∈ W,
      y ∈ Cartan A.G x → ∀ g : rationalPoints A.G, L f (g • y) = L f (g • x) :=
    ((RegularLocal.eventually_regular A.reductive x hx).mono fun _ h => h.1).and
      ((eventually_all_finset W).mpr fun f _ => eventually_match A.reductive hx (L f))
  have hg := RegularLocal.eventually_conj_cartan A.reductive x hx.1 _ he
  obtain ⟨_, ⟨g, y, hyC, ⟨hy, hW⟩, rfl⟩, hgood⟩ := mem_closure_iff_nhds.mp (hd x) _ hg
  have ht : stabilizer (rationalPoints A.G) x = stabilizer (rationalPoints A.G) y :=
    (RegularCartan.torus_eq_of_regular hx ⟨y,hyC⟩ hy).symm
  let R := restrictClosed (derived_closed A)
  have hS : S.comp R ∈ supportedOn (orbit (rationalPoints A.G) x) := by
    intro f hf
    apply hs
    rintro _ ⟨b,rfl⟩
    exact hf _ ⟨b, (RationalLie.conjugation A.G b).map_smul a.val v.val⟩
  obtain ⟨_, _⟩ := space_t2_locallyCompact (G := A.G)
  have := disconnected_lie A.G
  have := RationalLie.adjoint_continuous A.G
  obtain ⟨T,hT,hcov,heq⟩ := move (isClosed_orbit_of_regular A.reductive hx)
    (isClosed_orbit_of_regular A.reductive hy) ht A.χ (S.comp R) hS
    (fun b f h hh => hc b (R f) (R h) fun w => hh w.val)
  obtain ⟨p,c,hp⟩ := hgood T (by rwa [orbit_smul]) hcov
  refine ⟨p,c,fun f hf => ?_⟩
  exact (heq _ (hW f hf hyC)).symm.trans (LinearMap.congr_fun hp f)
end Langlands.Stabilization.Local.WeightedPadic.SliceTopology
