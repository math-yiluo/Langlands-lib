import Langlands.BaseChange.Unitary.UnramifiedCompactSections
import Langlands.BaseChange.Unitary.UnramifiedRadialFactors

noncomputable section

open MeasureTheory Filter Topology

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

namespace CompactSections

variable {M : RationalBorelModel k B} {w : B.W}
variable {D : ∀ χ ψ : B.UnramifiedCharacter, ψ.toMonoidHom = χ.weylCharacter w →
  WeylIntertwiner χ ψ}

def normalized (R : RootData T) (w : B.W)
    (D : ∀ χ ψ : B.UnramifiedCharacter, ψ.toMonoidHom = χ.weylCharacter w →
      WeylIntertwiner χ ψ) (χ ψ : B.UnramifiedCharacter) (h : ψ.toMonoidHom = χ.weylCharacter w) :
    WeylIntertwiner χ ψ :=
  (R.cNum χ w)⁻¹ • D χ ψ h

theorem map_fixed {χ ψ : B.UnramifiedCharacter} (A : WeylIntertwiner χ ψ)
    {f : B.principalSeries χ} {J : OpenSubgroup G}
    (hf : f ∈ fixedVectors (B.principalSeries χ).representation J.toSubgroup) :
    A f ∈ fixedVectors (B.principalSeries ψ).representation J.toSubgroup := by
  intro x
  exact (Representation.IntertwiningMap.isIntertwining _ _ A x f).symm.trans
    (congrArg A (hf x))

theorem map_standard (hI : UnramifiedBorelIwasawaDecomposition M)
    (hD : IsPolynomialIntertwiningFamily R w D) {χ ψ : B.UnramifiedCharacter}
    (h : ψ.toMonoidHom = χ.weylCharacter w) (hc : R.cNum χ w ≠ 0)
    {f : B.principalSeries χ} (hf : B.IsStandardSphericalVector χ f) :
    B.IsStandardSphericalVector ψ (normalized R w D χ ψ h f) := by
  apply (standard_iff hI).mpr
  intro κ
  change (R.cNum χ w)⁻¹ * B.eval ψ (D χ ψ h f) κ = 1
  rw [hD.2.1 χ ψ h f hf κ, inv_mul_cancel₀ hc]

theorem tendsto_normalized (hD : IsPolynomialIntertwiningFamily R w D)
    {ι : Type*} {l : Filter ι} {χ ψ : B.UnramifiedCharacter} (h : ψ.toMonoidHom = χ.weylCharacter w)
    (hu : χ.IsUnitary) {χs ψs : ι → B.UnramifiedCharacter}
    (hs : ∀ i, (ψs i).toMonoidHom = (χs i).weylCharacter w)
    (hc : ∀ t, Tendsto (fun s => ((χs s).toMonoidHom t : ℂ)) l (𝓝 (χ.toMonoidHom t : ℂ)))
    {f : B.principalSeries χ} {fs : ∀ s, B.principalSeries (χs s)} (J : OpenSubgroup G)
    (hf : f ∈ fixedVectors (B.principalSeries χ).representation J.toSubgroup)
    (hfs : ∀ s, fs s ∈ fixedVectors (B.principalSeries (χs s)).representation J.toSubgroup)
    (hlim : ∀ κ : B.level.subgroup,
      Tendsto (fun s => B.eval (χs s) (fs s) κ) l (𝓝 (B.eval χ f κ))) (κ : B.level.subgroup) :
    Tendsto (fun s => B.eval (ψs s) (normalized R w D (χs s) (ψs s) (hs s) (fs s)) κ) l
      (𝓝 (B.eval ψ (normalized R w D χ ψ h f) κ)) := by
  change Tendsto (fun s => (R.cNum (χs s) w)⁻¹ * B.eval (ψs s) (D _ _ (hs s) (fs s)) κ) l
    (𝓝 ((R.cNum χ w)⁻¹ * B.eval ψ (D χ ψ h f) κ))
  apply ((R.tendsto_cNum hc w).inv₀ (R.cNum_ne_zero hu w)).mul
  obtain ⟨m, a, t, x, hr⟩ := hD.1 J κ
  rw [hr χ ψ h f hf]
  simp_rw [fun s => hr _ _ (hs s) (fs s) (hfs s)]
  exact tendsto_finsetSum _ fun i _ => (tendsto_const_nhds.mul (hc (t i))).mul (hlim (x i))

theorem radial_limit (hI : UnramifiedBorelIwasawaDecomposition M)
    (hD : IsPolynomialIntertwiningFamily R w D) {χ ψ : B.UnramifiedCharacter}
    (h : ψ.toMonoidHom = χ.weylCharacter w) (hu : χ.IsUnitary) :
    HasUniformIntertwiningLimit R w χ ψ (normalized R w D χ ψ h) := by
  intro n ν hn hν U du χs f fs hfs
  let ψs := fun s => n.translate (χs s)
  have hs : ∀ s, (ψs s).toMonoidHom = (χs s).weylCharacter w := by
    intro s
    rw [← hn]
    rfl
  have hi := fun s (hpos : 0 < s) => hD.2.2 n hn (χs s) (ψs s) (hs s) (fs s)
    (R.radialTwist_inCone hu hν hpos w)
  refine ⟨fun s hpos κ => (hi s hpos κ).1, fun κ => ?_⟩
  obtain ⟨J, hJ⟩ := commonLevel hI f
  have ht := tendsto_normalized hD h hu hs (T.radialTwist_tendsto χ ν) J
    (hJ χ f (fun _ => rfl)) (fun s => hJ _ _ (hfs s))
    (fun x => by simp_rw [fun s => hfs s x]; exact tendsto_const_nhds) κ
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hpos
  change (R.cNum (χs s) w)⁻¹ * B.eval (ψs s) (D _ _ (hs s) (fs s)) κ = _
  rw [(hi s hpos κ).2, R.c_inv, mul_assoc]

end CompactSections

end Langlands.BaseChange.Unitary.PrincipalSeries
