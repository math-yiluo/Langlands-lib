import Langlands.Endoscopy.Weighted.TorusPullback

/-! # Pushout on the parameter side and separation of the ordinary pairing -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.TorusSequence
open Principal TorusEnlargement

variable {Γ U V : Type*} [Group Γ] [CommGroup U] [CommGroup V]
  {A P T : Type*} [CommGroup A] [CommGroup P] [CommGroup T]
  [MulDistribMulAction Γ A] [MulDistribMulAction Γ P] [MulDistribMulAction Γ T]
  (S : TorusSequence Γ A P T)

/-- Retraction to the kernel determined by the section. -/
def retract : P →* A where
  toFun x := S.coordinate (x := x) rfl
  map_one' := S.inj (by simpa only [map_one, mul_one] using S.coordinate_eq (x := 1) rfl)
  map_mul' x y := by
    apply S.inj
    apply mul_right_cancel (b := S.lift (S.proj (x * y)))
    rw [S.coordinate_eq, map_mul, map_mul, map_mul, mul_mul_mul_comm, S.coordinate_eq, S.coordinate_eq]

theorem inc_retract (x : P) : S.inc (S.retract x) = x / S.lift (S.proj x) :=
  (div_eq_iff_eq_mul.mpr (S.coordinate_eq (x := x) rfl).symm).symm

theorem retract_smul (σ : Γ) (x : P) :
    S.retract (σ • x) = σ • S.retract x * S.defect σ (S.proj x) := by
  apply S.inj
  rw [inc_retract, map_mul, S.eq_inc, inc_retract, S.inc_defect, smul_div',
    div_mul_div_cancel, S.eq_proj]

variable {P₀ T₀ : Type*} [CommGroup P₀] [CommGroup T₀]
  [MulDistribMulAction Γ P₀] [MulDistribMulAction Γ T₀]
  {S₀ : TorusSequence Γ T₀ P₀ A} {C : TorusComplex Γ U V}

namespace Coordinates
variable {S} (c : S₀.Coordinates S C)

/-- Map from the middle of the first sequence to the enlarged degree zero. -/
def fromMiddle : P₀ →* U × A := (c.coroot.comp S₀.retract).prod S₀.proj

theorem fromMiddle_eq (σ : Γ) (x : P₀) :
    c.fromMiddle (σ • x) = c.enlarge.act₀ σ (c.fromMiddle x) := by
  apply Prod.ext
  · change c.coroot (S₀.retract (σ • x)) =
      C.act₀ σ (c.coroot (S₀.retract x)) * c.coroot (S₀.defect σ (S₀.proj x))
    rw [retract_smul, map_mul, c.coroot_eq]
  · exact S₀.eq_proj σ x

variable [TopologicalSpace Γ]

def inclusion [TopologicalSpace P₀] (hc : ∀ f : Γ → P₀, Continuous f → c.regular (c.fromMiddle ∘ f)) :
    (TorusComplex.parameters (MulDistribMulAction.toMulAut Γ P₀)).Map c.enlarge.cochain :=
  TorusComplex.inclusion _ _ c.fromMiddle c.fromMiddle_eq (fun x => c.killed (S₀.retract x)) hc

variable {W U' V' A' P' T' P₁ T₁ : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] [CommGroup A'] [CommGroup P'] [CommGroup T']
  [CommGroup P₁] [CommGroup T₁] [TopologicalSpace P₁]
  [MulDistribMulAction W A'] [MulDistribMulAction W P'] [MulDistribMulAction W T']
  [MulDistribMulAction W P₁] [MulDistribMulAction W T₁]
  {S₁ : TorusSequence W T₁ P₁ A'} {S' : TorusSequence W A' P' T'}
  {D : TorusComplex W U' V'} (d : S₁.Coordinates S' D)
  (hc : ∀ f : W → P₁, Continuous f → d.regular (d.fromMiddle ∘ f))
  (Q : C.Pairing D) (M : c.enlarge.point.Pairing d.enlarge.cochain)
  (B : c.enlarge.full.Pairing d.enlarge.full)
  (N : (TorusComplex.points (MulDistribMulAction.toMulAut Γ P)).Pairing
    (TorusComplex.parameters (MulDistribMulAction.toMulAut W P₁)))

/-- The factor contributed by a parameter coming from the middle term is an
ordinary pairing. The other factor uses the reduced representatives. -/
theorem separate (hp : TorusComplex.Natural c.enlarge.forgetPoint d.enlarge.includeCochain M Q)
    (hb : TorusComplex.Natural c.enlarge.includeFull d.enlarge.dropPoint M B)
    (hn : TorusComplex.Natural c.projection (d.inclusion hc) M N)
    {x : (Γ → U) × V} {y : (W → U') × V'} (hx : C.IsCycle x) (hy : D.IsCycle y)
    {v : P} (hv : S.proj v = c.root x.2) (ha : ∀ σ,
      c.enlarge.act σ (S.coordinate hv) * c.enlarge.right σ x.2 = S.coordinate hv)
    (hr : c.regular (c.enlarge.reduce x (S.coordinate hv)).1) {f : W → P₁}
    (hf : (TorusComplex.parameters (MulDistribMulAction.toMulAut W P₁)).IsCycle (f, 1))
    (hs : ∀ w, (S₁.proj (f w))⁻¹ = d.enlarge.right w y.2)
    (ht : d.regular (d.enlarge.remove y (d.fromMiddle ∘ f)).1) :
    Q.pair x y = N.pair (1, v) (f, 1) *
      B.pair (c.enlarge.reduce x (S.coordinate hv)) (d.enlarge.remove y (d.fromMiddle ∘ f)) := by
  have hu : d.enlarge.cochain.IsCycle (d.fromMiddle ∘ f, 1) := (d.inclusion hc).cycle hf
  rw [c.enlarge.pair d.enlarge Q M B hp hb hx hy _ ha hr _ hu hs ht]
  have he := hn _ _ (c.enlarge.liftPoint_cycle hx _ ha) hf
  rw [c.projection_push hv] at he
  exact congrArg (· * _) he

end Coordinates
end Langlands.Endoscopy.Weighted.TorusSequence
