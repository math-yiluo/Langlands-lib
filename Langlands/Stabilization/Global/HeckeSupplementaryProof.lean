import Langlands.Stabilization.Global.HeckeSupplementary

/-! # From rows and lifted actions to supplementary localizations -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical
open CategoryTheory AlgebraicGeometry Langlands.Global

namespace Langlands.Stabilization.Global
universe u i s h m j v w t o p k z y d a₁ b₁ c₁ y₁ t₁ g

theorem heckeSupplementary :
    HeckeSupplementaryStatement.{u,i,s,h,m,j,v,w,t,o,p,k,z,y,d,a₁,b₁,c₁,y₁,t₁,g} := by
  intro aux F _ _ X I W _ _ L a C B P q H datum ell σ e Y E hadm hrows hind
  let A := H.family datum ell σ
  constructor
  · intro l V
    have hcover := (aux.outside (D := X.D)).2 E.positive (fun j => (H.Y j).U.K)
      (H.RowsAt.{u,i,s,h,m,j,v,w,t,o,p,k,z,y,d,a₁,b₁,c₁,y₁,t₁} datum ell σ Y E)
      (fun j => (H.Y j).levels)
    obtain ⟨K, hK, hV, hl⟩ := hcover (by
      intro j S
      obtain ⟨K,hK,hS,hj⟩ := hrows j S
      refine ⟨K,hK,hS,?_,hj⟩
      obtain ⟨_,_,_,_,_,⟨M⟩,_⟩ := hK
      exact ⟨M.tensor⟩) l V
    obtain ⟨hsrc,hini,hact,central,hq,⟨M⟩,hplaced⟩ := hK
    obtain ⟨D,hD⟩ := aux.comparison aux.rows H datum ell σ hadm K central M hsrc hini hact
    have reg := (aux.localization aux.regular (A := A)).1 K D
    have hr := fun v => (aux.regular.rows aux.regular.orbits aux.regular.standard
      aux.regular.separation aux.regular.interpolation (K.R v)).2 (D.presentation v)
    refine ⟨⟨K,reg.inputs,reg.finite,hq,D.model,fun v => (D.presentation v).orbit,
      fun v => (hr v).2.1,fun v => (hr v).2.2.1,?_⟩,hV,hl⟩
    intro he τ hτ
    let v : K.S := ⟨q,hq⟩
    obtain ⟨b,hb,hvalue⟩ := aux.descent aux.average aux.levi aux.ideal aux.idealRow
      aux.linear aux.regular.linear aux.cyclic aux.cyclicRow (K.R v) (central v)
      (Y.basis τ) _ (hplaced he τ hτ) (fun hz => hτ ((Y.trivial τ).mpr hz))
    exact ⟨b,fun h => hb ((hD v b).mp h),hvalue⟩
  · intro T
    obtain ⟨U,M,⟨h⟩⟩ := hind T
    exact ⟨U,M,(aux.standard aux.ideal aux.linear aux.cyclic).2 aux.rows.fourier
      aux.rows.trace M _ h⟩

end Langlands.Stabilization.Global
