import Langlands.Stabilization.Geometric.TorusHaarNormalization

/-! Orbital blocks on a torus as lines of point evaluations. -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.TorusPointBasis
open GeometricTests GlobalCentralTorus.Character
attribute [local instance] Component.pointTopology partTopology

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {i : M.Index} (ht : IsTorus (M.component i).G) (hM : Subsingleton M.Index)

private theorem selfClass (s : ζ.SS V) : W.HasSemisimpleClass (W.domain V) s.val s.val := by
  obtain ⟨j,x,hx,hs,_⟩ := s.property
  refine ⟨j,x,x,hx,hx,fun v => ⟨hs v,1,?_,Commute.one_right _,(mul_one _).symm⟩⟩
  intro n ρ
  rw [map_one,Matrix.GeneralLinearGroup.coe_one,sub_self]
  exact ⟨1,pow_one _⟩

private theorem mem_block (s : ζ.SS V) : s ∈ (blockOf s).val := by
  obtain ⟨j,x,hx,_⟩ := s.property
  have hm : (⟨j,x.val⟩ : M.Points V) ∈ s.val := hx.symm ▸ W.mem_orbit _ _ _
  exact ⟨_,_,hm,hm,fun _ => MultipleGroup.GeometricallyConjugate.refl _⟩

include ht hM in
theorem semisimple_val (c : ζ.OrbitalClass V) : c.semisimpleClass.val = c.val := by
  apply GlobalCentralTorus.HasSemisimpleClass.unique c.property.choose_spec
  obtain ⟨_,j,x,_,hx,_⟩ := c.property
  refine ⟨j,x,x,hx,hx,fun v => ⟨?_,1,?_,Commute.one_right _,(mul_one _).symm⟩⟩
  · exact (Component.stronglyRegular_of_torus (GlobalKGroup.localTorus_of_torus ht hM j v) _).1
  · intro n ρ
    rw [map_one,Matrix.GeneralLinearGroup.coe_one,sub_self]
    exact ⟨1,pow_one _⟩

include ht hM in
private theorem injective : Function.Injective (fun c : ζ.OrbitalClass V => blockOf c.semisimpleClass) := by
  intro c d e
  have hm := mem_block d.semisimpleClass
  rw [← show blockOf c.semisimpleClass = blockOf d.semisimpleClass from e] at hm
  obtain ⟨x,y,hx,hy,h⟩ := hm
  rw [semisimple_val ht hM c] at hx
  rw [semisimple_val ht hM d] at hy
  exact eq_of_stableRelated ht hM hx hy fun v => ⟨1,by rw [map_one,one_mul]; exact h v⟩

/-- Every stable semisimple part of a torus carries exactly one orbital label. -/
def parts (ht : IsTorus (M.component i).G) (hM : Subsingleton M.Index) :
    ζ.OrbitalClass V ≃ ζ.Part V := by
  refine Equiv.ofBijective _ ⟨injective ht hM, ?_⟩
  intro p
  obtain ⟨s,hs⟩ := p.property
  let c : ζ.OrbitalClass V := ⟨s.val,s,selfClass s⟩
  refine ⟨c,?_⟩
  change blockOf c.semisimpleClass = p
  rw [c.semisimpleClass_eq s (selfClass s)]
  exact Subtype.ext hs

/-- Pointwise nonvanishing needed for evaluation to span a line at each orbit. -/
def Detects (T : GeometricTests ζ V) : Prop :=
  ∀ x : W.Domain V, ∃ f : T.space, f.val x ≠ 0

variable (T : GeometricTests ζ V) (h : Detects T)

private theorem hasPoint (c : ζ.OrbitalClass V) :
    ∃ x : W.Domain V, forgetHeight W V x ∈ c.val := by
  obtain ⟨_,j,x,_,hx,_⟩ := c.property
  exact ⟨⟨j,x⟩,hx.symm ▸ W.mem_orbit _ _ _⟩

def point (c : ζ.OrbitalClass V) : W.Domain V := (hasPoint c).choose

theorem point_mem (c : ζ.OrbitalClass V) : forgetHeight W V (point c) ∈ c.val :=
  (hasPoint c).choose_spec

def evaluation (c : ζ.OrbitalClass V) : T.space →ₗ[ℂ] ℂ :=
  (LinearMap.proj (point c)).comp T.space.subtype

include h in
theorem evaluation_ne (c : ζ.OrbitalClass V) : evaluation T c ≠ 0 := by
  obtain ⟨f,hf⟩ := h (point c)
  exact fun he => hf (DFunLike.congr_fun he f)

def line (h : Detects T) (c : ζ.OrbitalClass V) :
    Module.Basis PUnit.{u+1} ℂ (Submodule.span ℂ {evaluation T c}) :=
  (Module.Basis.singleton _ ℂ).map
    (LinearEquiv.toSpanNonzeroSingleton ℂ _ _ (evaluation_ne T h c))

theorem line_apply (c : ζ.OrbitalClass V) (a : PUnit.{u+1}) :
    (line T h c a).val = evaluation T c := by
  simp [line]

private theorem support (c : ζ.OrbitalClass V) (f : T.space) (hd : Disjoint (T.support f) c.val) :
    evaluation T c f = 0 := by
  let _ := domainTopology W V
  by_contra hn
  exact Set.disjoint_left.mp hd ⟨point c,subset_closure hn,rfl⟩ (point_mem c)

/-- The orbital-only dual. Both coordinate systems use the same point in
each class. The construction leaves transverse derivatives out of the dual. -/
def basis (ht : IsTorus (M.component i).G) (hM : Subsingleton M.Index)
    (T : GeometricTests ζ V) (h : Detects T) : DistributionBasis ζ V T where
  stablyNull := ⊥
  U p := Submodule.span ℂ {evaluation T ((parts ht hM).symm p)}
  gamma _ := PUnit
  delta _ := PUnit
  A p := line T h ((parts ht hM).symm p)
  B p := line T h ((parts ht hM).symm p)
  semisimple := fun a => ((parts ht hM).symm a.1).semisimpleClass
  liesOver := by
    intro a
    have hm := mem_block ((parts ht hM).symm a.1).semisimpleClass
    change _ ∈ (parts ht hM ((parts ht hM).symm a.1)).val at hm
    rwa [Equiv.apply_symm_apply] at hm
  supported := by
    intro a
    rw [line_apply]
    let c := (parts ht hM).symm a.1
    refine ⟨{c.val}, Set.finite_singleton _, ?_, ?_⟩
    · rintro _ rfl
      exact c.property.choose_spec
    · rw [Set.sUnion_singleton]
      exact support T c
  orbital := ⟨fun c => ⟨parts ht hM c,PUnit.unit⟩,
    fun _ _ e => (parts ht hM).injective (congrArg Sigma.fst e)⟩
  orbitalPart := by
    intro c
    change W.HasSemisimpleClass (W.domain V) c.val
      ((parts ht hM).symm (parts ht hM c)).semisimpleClass.val
    rw [Equiv.symm_apply_apply]
    exact c.property.choose_spec
  orbitalSupport := by
    intro c
    change ∀ f : T.space, Disjoint (T.support f) c.val →
      (line T h ((parts ht hM).symm (parts ht hM c)) PUnit.unit).val f = 0
    rw [line_apply, Equiv.symm_apply_apply]
    exact support T c

theorem invariant (c : ζ.OrbitalClass V) :
    (basis ht hM T h).invariant ((basis ht hM T h).orbital c) = evaluation T c := by
  change (line T h ((parts ht hM).symm (parts ht hM c)) PUnit.unit).val = _
  rw [line_apply, Equiv.symm_apply_apply]

theorem values : (basis ht hM T h).TorusValues ht hM := by
  rintro ⟨j,x⟩
  let c := ζ.orbitalOfTorus ht hM x
  obtain ⟨a,ha⟩ := GeometricTests.torus_translate ht hM (x := x) (y := (point c).2)
    (point_mem c) T
  exact ⟨a,fun f => by rw [invariant]; exact ha f⟩

theorem normalized : Nonempty (basis ht hM T h).RegularNormalization :=
  ((basis ht hM T h).torus_normalization_iff ht hM).mpr ⟨rfl, values ht hM T h⟩

include ht hM in
theorem detects_of_normalization {D : DistributionBasis ζ V T} (N : D.RegularNormalization) :
    Detects T := by
  intro x
  obtain ⟨a,ha⟩ := N.torus_ratio ht hM x
  by_contra! hn
  apply D.invariant_ne_zero (D.orbital (ζ.orbitalOfTorus ht hM x.2))
  ext f
  rw [ha,hn,mul_zero]
  rfl

theorem orbital_surjective : Function.Surjective (basis ht hM T h).orbital := by
  rintro ⟨p,a⟩
  refine ⟨(parts ht hM).symm p, ?_⟩
  change (⟨parts ht hM ((parts ht hM).symm p), PUnit.unit⟩ : Σ _ : ζ.Part V, PUnit.{u+1}) = ⟨p,a⟩
  rw [Equiv.apply_symm_apply]
  exact congrArg (fun b : PUnit.{u+1} => (⟨p,b⟩ : Σ _ : ζ.Part V, PUnit.{u+1}))
    (Subsingleton.elim _ _)

theorem transfer (a : (basis ht hM T h).ΔE) :
    (basis ht hM T h).transfer a = Finsupp.single a 1 := by
  let D := basis ht hM T h
  let b : D.Γ := a
  let e : D.gamma b.1 ↪ D.Γ := Function.Embedding.sigmaMk b.1
  exact (congrArg (Finsupp.embDomain e) ((D.A b.1).repr_self b.2)).trans
    (Finsupp.embDomain_single e b.2 1)

theorem inverse (a : (basis ht hM T h).Γ) :
    (basis ht hM T h).inverse a = Finsupp.single a 1 :=
  transfer ht hM T h a

theorem stableSpan : (basis ht hM T h).StableSpan := by
  let D := basis ht hM T h
  intro p d
  have hb : D.stablyNull = ⊥ := rfl
  have hall : {a | (⟨p,a⟩ : D.ΔE) ∈ D.Δ} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    change D.stablyNull ≤ LinearMap.ker (D.endoscopic ⟨p,a⟩)
    rw [hb]
    exact bot_le
  rw [hall, Set.image_univ, Module.Basis.span_eq]
  exact iff_of_true (hb.le.trans bot_le) trivial

end Langlands.Stabilization.Geometric.TorusPointBasis
