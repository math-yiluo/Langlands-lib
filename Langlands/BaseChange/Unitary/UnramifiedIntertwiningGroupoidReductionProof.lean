import Langlands.BaseChange.Unitary.UnramifiedNormalizedFamily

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
variable {M : RationalBorelModel k B} {RM : RationalRootModel M R}

private theorem unique_standard (M : RationalBorelModel k B) (hB : B.IsIwasawa)
    {χ ψ : B.UnramifiedCharacter}
    (hm : ∀ A A' : WeylIntertwiner χ ψ, A ≠ 0 → ∃ z : ℂ, A' = z • A)
    (A A' : WeylIntertwiner χ ψ)
    (hA : ∀ f, B.IsStandardSphericalVector χ f → B.IsStandardSphericalVector ψ (A f))
    (hA' : ∀ f, B.IsStandardSphericalVector χ f → B.IsStandardSphericalVector ψ (A' f)) :
    A = A' := by
  obtain ⟨f, hf⟩ := spherical M hB χ
  have ha := (hA f hf).2
  have ha' := (hA' f hf).2
  have hn : A ≠ 0 := by
    intro h
    rw [h] at ha
    exact zero_ne_one (α := ℂ) ha
  obtain ⟨z, rfl⟩ := hm A A' hn
  change z * B.eval ψ (A f) 1 = 1 at ha'
  rw [ha, mul_one] at ha'
  rw [ha', one_smul]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
private theorem weyl_mul {w v : B.W} {χ ψ ξ : B.UnramifiedCharacter}
    (hw : ξ.toMonoidHom = ψ.weylCharacter w) (hv : ψ.toMonoidHom = χ.weylCharacter v) :
    ξ.toMonoidHom = χ.weylCharacter (w * v) := by
  rw [hw]
  ext t : 1
  simp only [BorelData.UnramifiedCharacter.weylCharacter, hv, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, mul_inv_rev, map_mul, MulAut.mul_apply]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
private theorem weyl_one (χ : B.UnramifiedCharacter) : χ.toMonoidHom = χ.weylCharacter 1 := by
  ext t : 1
  simp [BorelData.UnramifiedCharacter.weylCharacter]

private theorem id_law (hI : UnramifiedBorelIwasawaDecomposition M) (hB : B.IsIwasawa)
    (hG : UnramifiedGenericMultiplicityOne R M RM)
    {D : ∀ χ ψ : B.UnramifiedCharacter, ψ.toMonoidHom = χ.weylCharacter 1 → WeylIntertwiner χ ψ}
    (hD : IsPolynomialIntertwiningFamily R 1 D) (χ : B.UnramifiedCharacter)
    (h : χ.toMonoidHom = χ.weylCharacter 1) (hu : χ.IsUnitary) :
    normalized R 1 D χ χ h = Representation.IntertwiningMap.id _ := by
  obtain ⟨χs, hc, hm⟩ := hG χ
  have hs := fun s => weyl_one (χs s)
  have he : ∀ᶠ s in atTop, normalized R 1 D (χs s) (χs s) (hs s) =
      Representation.IntertwiningMap.id _ := by
    filter_upwards [(R.tendsto_cNum hc 1).eventually_ne (R.cNum_ne_zero hu 1)] with s hn
    exact unique_standard M hB (hm s _ _ (hs s)) _ _
      (fun _ hf => map_standard hI hD (hs s) hn hf) (fun _ hf => hf)
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply principalSeries_eq_of_eval_level hI
  intro κ
  choose fs hfs using fun s => extend M hB f (χs s)
  obtain ⟨J, hJ⟩ := commonLevel hI f
  have ht := tendsto_normalized hD h hu hs hc J (hJ χ f (fun _ => rfl))
    (fun s => hJ _ _ (hfs s)) (fun x => by simp_rw [fun s => hfs s x]; exact tendsto_const_nhds) κ
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with s hse
  rw [hse]
  exact (hfs s κ).symm

private theorem comp_law (hI : UnramifiedBorelIwasawaDecomposition M)
    (hC : UnramifiedHyperspecialChamber R M RM) (hG : UnramifiedGenericMultiplicityOne R M RM)
    {D : ∀ (w : B.W) (χ ψ : B.UnramifiedCharacter), ψ.toMonoidHom = χ.weylCharacter w →
      WeylIntertwiner χ ψ} (hD : ∀ w, IsPolynomialIntertwiningFamily R w (D w))
    (w v : B.W) (χ ψ ξ : B.UnramifiedCharacter) (hw : ξ.toMonoidHom = ψ.weylCharacter w)
    (hv : ψ.toMonoidHom = χ.weylCharacter v) (hwv : ξ.toMonoidHom = χ.weylCharacter (w * v))
    (hu : χ.IsUnitary) :
    normalized R (w * v) (D (w * v)) χ ξ hwv =
      (normalized R w (D w) ψ ξ hw).comp (normalized R v (D v) χ ψ hv) := by
  have hB := isIwasawa hI hC
  obtain ⟨χs, hc, hm⟩ := hG χ
  obtain ⟨n, hn⟩ := hC.2.1 v
  obtain ⟨m, hm'⟩ := hC.2.1 w
  let ψs := fun s => n.translate (χs s)
  let ξs := fun s => m.translate (ψs s)
  have hs : ∀ s, (ψs s).toMonoidHom = (χs s).weylCharacter v := by rw [← hn]; intro; rfl
  have ht : ∀ s, (ξs s).toMonoidHom = (ψs s).weylCharacter w := by rw [← hm']; intro; rfl
  have hp := fun s => weyl_mul (ht s) (hs s)
  have hu' : ψ.IsUnitary := by
    intro t
    rw [hv]
    exact hu _
  have hc' : ∀ t, Tendsto (fun s => ((ψs s).toMonoidHom t : ℂ)) atTop
      (𝓝 (ψ.toMonoidHom t : ℂ)) := by
    intro t
    simp_rw [hs, hv]
    exact hc _
  have he : ∀ᶠ s in atTop,
      normalized R (w * v) (D (w * v)) (χs s) (ξs s) (hp s) =
        (normalized R w (D w) (ψs s) (ξs s) (ht s)).comp
          (normalized R v (D v) (χs s) (ψs s) (hs s)) := by
    filter_upwards [(R.tendsto_cNum hc (w * v)).eventually_ne (R.cNum_ne_zero hu _),
      (R.tendsto_cNum hc v).eventually_ne (R.cNum_ne_zero hu _),
      (R.tendsto_cNum hc' w).eventually_ne (R.cNum_ne_zero hu' _)] with s h1 h2 h3
    exact unique_standard M hB (hm s _ _ (hp s)) _ _
      (fun _ hf => map_standard hI (hD _) (hp s) h1 hf)
      (fun _ hf => map_standard hI (hD _) (ht s) h3 (map_standard hI (hD _) (hs s) h2 hf))
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply principalSeries_eq_of_eval_level hI
  intro κ
  choose fs hfs using fun s => extend M hB f (χs s)
  obtain ⟨J, hJ⟩ := commonLevel hI f
  have hf := hJ χ f (fun _ => rfl)
  have hfs' := fun s => hJ _ _ (hfs s)
  have hl : ∀ x : B.level.subgroup, Tendsto (fun s => B.eval (χs s) (fs s) x) atTop
      (𝓝 (B.eval χ f x)) := by
    intro x
    simp_rw [fun s => hfs s x]
    exact tendsto_const_nhds
  have hleft := tendsto_normalized (hD _) hwv hu hp hc J hf hfs' hl κ
  have hmid := tendsto_normalized (hD _) hv hu hs hc J hf hfs' hl
  have hright := tendsto_normalized (hD _) hw hu' ht hc' J
    (map_fixed (normalized R v (D v) χ ψ hv) hf)
    (fun s => map_fixed (normalized R v (D v) _ _ (hs s)) (hfs' s)) hmid κ
  refine tendsto_nhds_unique (hleft.congr' ?_) hright
  filter_upwards [he] with s hse
  rw [hse]
  rfl

end CompactSections

open CompactSections

section
variable (R)

theorem unramifiedIntertwiningGroupoidReduction (M : RationalBorelModel k B)
    (RM : RationalRootModel M R) : UnramifiedIntertwiningGroupoidReduction R M RM := by
  intro hI hC hG hP
  choose D hD using hP
  refine ⟨fun w => normalized R w (D w), ?_, ?_, ?_, ?_⟩
  · exact fun w _ _ h hu => radial_limit hI (hD w) h hu
  · exact fun w _ _ h hu _ hf => map_standard hI (hD w) h (R.cNum_ne_zero hu w) hf
  · exact id_law hI (isIwasawa hI hC) hG (hD 1)
  · exact comp_law hI hC hG hD
end

variable {M : RationalBorelModel k B} {RM : RationalRootModel M R}

theorem uniform_of_hasUniformIntertwiningLimit
    (hI : UnramifiedBorelIwasawaDecomposition M) (hC : UnramifiedHyperspecialChamber R M RM)
    {χ : B.UnramifiedCharacter} {w : B.W} {A : Endomorphism χ} (hu : χ.IsUnitary)
    (hA : HasUniformIntertwiningLimit R w χ χ A) :
    IsUniformlyNormalizedSelfIntertwiner R χ w A := by
  obtain ⟨n, hn⟩ := hC.2.1 w
  obtain ⟨ν, hν⟩ := hC.2.2
  refine ⟨⟨n, ν, hn, hν, ?_⟩, hA⟩
  intro U du χs f
  choose fs hfs using fun s => extend M (isIwasawa hI hC) f (χs s)
  obtain ⟨hi, hl⟩ := hA n ν hn hν f fs hfs
  refine ⟨fs, hfs, fun s hs => ?_, hl⟩
  have he := R.radialTwist_inCone hu hν hs w
  exact ⟨he, R.c_ne_zero_inCone he, hi s hs⟩

theorem unramifiedUniformSelfIntertwinerExistence_of_groupoid
    (hI : UnramifiedBorelIwasawaDecomposition M) (hC : UnramifiedHyperspecialChamber R M RM)
    (hA : UnramifiedIntertwiningGroupoid R M RM) :
    UnramifiedUniformSelfIntertwinerExistence R M RM := by
  obtain ⟨A, hlim, hsph, -⟩ := hA
  intro χ hu w hw
  have hw' : χ.toMonoidHom = χ.weylCharacter w := Eq.symm hw
  refine ⟨A w χ χ hw', uniform_of_hasUniformIntertwiningLimit hI hC hu (hlim w χ χ hw' hu), ?_⟩
  intro f hf
  apply principalSeries_eq_of_eval_level hI
  intro κ
  exact ((standard_iff hI).mp (hsph w χ χ hw' hu f hf) κ).trans ((standard_iff hI).mp hf κ).symm

theorem unramifiedUniformSelfIntertwinerCocycle_of_groupoid
    (hI : UnramifiedBorelIwasawaDecomposition M) (hC : UnramifiedHyperspecialChamber R M RM)
    (hA : UnramifiedIntertwiningGroupoid R M RM) :
    UnramifiedUniformSelfIntertwinerCocycle R M RM := by
  obtain ⟨F, hlim, _, _, hmul⟩ := hA
  intro χ hu w hw v hv A A' A'' hA hA' hA''
  have he : ∀ (u : B.W) (h : u ∈ χ.stabilizer) (E : Endomorphism χ),
      IsUniformlyNormalizedSelfIntertwiner R χ u E → E = F u χ χ (Eq.symm h) := by
    intro u h E hE
    exact eq_of_isNormalizedSelfIntertwiner_of_isUniformly R hI hE.1
      (uniform_of_hasUniformIntertwiningLimit hI hC hu (hlim u χ χ _ hu))
  rw [he w hw A hA, he v hv A' hA', he (w * v) (mul_mem_stabilizer hw hv) A'' hA'']
  exact hmul w v χ χ χ _ _ _ hu

end Langlands.BaseChange.Unitary.PrincipalSeries
